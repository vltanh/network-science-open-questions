module

public import SparseColours.Correlation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {m n Γ : ℕ}
variable {D F : Graph V → ℝ}
open Real (sqrt exp)

open Filter Topology

def atSize (m : ℕ) (F : Graph V → ℝ) := fun ω : Fresh V m => F (edgeBag ω)

lemma shift_mean (hm : m ≤ lengthAll V) (F : Graph V → ℝ) (t : ℝ) :
    draws (onSimple fun x => t - F x) m 0 = proportion V m * (t - avg (atSize m F)) := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  rw [distinct_test hm,avg_sub,avg_const]; rfl

lemma shift_square (hn : 2 ≤ Fintype.card V) (hl : m ≤ Γ*Fintype.card V) (hm : m ≤ lengthAll V)
    (F : Graph V → ℝ) (t : ℝ) :
    draws (fun x => (onSimple (fun y => t-F y) x)^2) m 0 ≤
      variance (atSize m F) + (t - avg (atSize m F))^2 := by
  have := Fintype.card_pos_iff.mp (fresh_pos hm)
  have h (x : Graph V) : (onSimple (fun y => t-F y) x)^2 = onSimple (fun y => (t-F y)^2) x := by
    unfold onSimple; split <;> simp
  simp only [h]
  rw [distinct_test hm,← centered]
  exact mul_le_of_le_one_left (avg_nonneg fun _ => sq_nonneg _) (proportion_range hn hl hm).2

def leafFactor (Γ : ℕ) := 16 * (penalty Γ * exp (4*Γ))^2

lemma leafFactor_pos (Γ : ℕ) : 0 < leafFactor Γ := by
  have : 0 < penalty Γ := Real.exp_pos _
  unfold leafFactor
  positivity

lemma basic_rate (hn : 4 ≤ Fintype.card V) (hl : m < Γ * Fintype.card V)
    (hm : m < lengthAll V) (hf : ignoresLeaves F) :
    let X := atSize m F
    let Y := atSize (m+1) F
    Fintype.card V * (avg X - avg Y)^2 ≤
      leafFactor Γ * (variance X + variance Y + (avg X - avg Y)^2) := by
  intro X Y
  let t := avg Y
  let Z := onSimple fun y => t - F y
  have hn' : 2 ≤ Fintype.card V := by omega
  have hz (x : Graph V) (e : Pair V) (h : degree (incident e.val.1) x = 0) :
      Z (e ::ₘ x) = Z x := by
    simp only [Z,onSimple,Multiset.map_cons,Multiset.nodup_cons,unused_key h,
      not_false_eq_true,true_and,hf x e (degree_miss h)]
  have he := (fluct_transfer hn' m hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add (shift_square hn' hl.le hm.le F t) (shift_square hn' hl hm F t)) (by norm_num))
  unfold Z t Y at he
  rw [shift_mean hm.le,shift_mean hm,sub_self,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,← mul_assoc (decay V ^ m),mul_pow,sub_sq_comm (avg (atSize (m+1) F))] at he
  let d := penalty Γ * exp (4*Γ)
  let u := decay V ^ m * proportion V m
  have h₀ : 1 ≤ d*u := by
    have hh := (inv_le_iff_one_le_mul₀ (show 0 < penalty Γ from Real.exp_pos _)).mp
      (proportion_range hn' hl.le hm.le).1
    unfold d u
    linarith only [one_le_mul_of_one_le_of_one_le hh (decay_bound hn hl.le)]
  have ht : 1 ≤ d^2 * u^2 := by rw [← mul_pow]; exact one_le_pow₀ h₀
  have hx := mul_le_mul_of_nonneg_left ht (show 0 ≤ (Fintype.card V:ℝ)*(avg X-avg Y)^2
    by positivity)
  unfold d u X Y at hx
  unfold X Y
  unfold leafFactor
  linarith only [hx,mul_le_mul_of_nonneg_left he (sq_nonneg (penalty Γ * exp (4*Γ)))]

theorem sensitivity (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ F : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves F →
      let X := fun ω : Fresh (Fin n) m => F (edgeBag ω)
      let Y := fun ω : Fresh (Fin n) (m+1) => F (edgeBag ω)
      n * (avg X - avg Y)^2 ≤ C * (variance X + variance Y) := by
  refine ⟨2*leafFactor Γ,mul_pos (by norm_num) (leafFactor_pos _),?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (2*Γ+2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*leafFactor Γ))]
    with n hn hn' hx
  intro m hm F hf X Y
  have h := basic_rate (Γ:=Γ) (m:=m) (by simpa) (by simpa) (by
    rw [lengthAll,Fintype.card_fin]
    exact hm.trans (many_edges hn')) hf
  rw [Fintype.card_fin] at h
  have hh : (n:ℝ) * (avg X - avg Y)^2 ≤ leafFactor Γ *
      (variance X + variance Y + (avg X - avg Y)^2) := by
    dsimp only at h
    convert! h using 1 <;> congr!
  linarith only [hh,mul_le_mul_of_nonneg_right hx (sq_nonneg (avg X - avg Y))]

end SparseColours.Occ
