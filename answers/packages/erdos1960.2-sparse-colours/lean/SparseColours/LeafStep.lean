module

public import SparseColours.Isolated

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m : ℕ}

def leafShare (m : ℕ) (x : Graph V) : ℝ := (m+1:ℝ)⁻¹ * leaves x

lemma leafShare_first (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (leafShare m) (m+1) (0 : Graph V) = decay V ^ m := by
  unfold leafShare
  rw [draws_mul,leaves_first hn]
  field_simp

lemma leafShare_second (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x => leafShare m x ^ 2) (m+1) (0 : Graph V) ≤
      (decay V ^ m)^2 + 8 / Fintype.card V := by
  simp only [leafShare,mul_pow,draws_mul]
  refine (mul_le_mul_of_nonneg_left (leaves_second hn m) (by positivity :
    0 ≤ ((m+1:ℝ)⁻¹)^2)).trans_eq ?_
  field_simp

lemma mean_error (hn : 2 ≤ Fintype.card V) {D : Graph V → ℝ} {μ : ℝ} (m : ℕ)
    (h : draws D m 0 = μ)
    (hv : draws (fun x => D x ^ 2) m 0 ≤ μ^2 + 8 / Fintype.card V) :
    draws (fun x => |D x - μ|) m 0 ≤ 3 / Real.sqrt (Fintype.card V) := by
  have := pair_nonempty hn
  have hp := cast_pos hn
  have hh := jensen_sq (fun ω : Fin m → Pair V => |D (lastGraph 0 ω) - μ|)
  simp only [sq_abs] at hh
  rw [last_avg (fun x => |D x - μ|),last_avg (fun x => (D x - μ)^2)] at hh
  simp only [sub_sq,draws_add,draws_sub,draws_const] at hh
  have he : draws (fun x => 2 * D x * μ) m 0 = (2 * μ) * μ := by
    simp only [mul_right_comm (2:ℝ) (D _) μ,draws_mul,h]
  rw [he] at hh
  have hs : draws (fun x => |D x - μ|) m 0 ^ 2 ≤ (3 / Real.sqrt (Fintype.card V))^2 := by
    rw [div_pow,Real.sq_sqrt hp.le]
    simp only [div_eq_mul_inv] at hv ⊢
    linarith only [hh,hv,inv_pos.mpr hp]
  exact (sq_le_sq₀ (draws_nonneg (fun x => abs_nonneg _) _ _) (by positivity)).mp hs

lemma plug (hn : 2 ≤ Fintype.card V) {D F : Graph V → ℝ} {μ : ℝ} (m : ℕ)
    (h : draws D m 0 = μ)
    (hv : draws (fun x => D x ^ 2) m 0 ≤ μ^2 + 8 / Fintype.card V)
    (hf : ∀ x, 0 ≤ F x) (hf1 : ∀ x, F x ≤ 1) :
    μ * draws F m 0 ≤ draws (fun x => D x * F x) m 0 + 3 / Real.sqrt (Fintype.card V) ∧
      draws (fun x => D x * F x) m 0 ≤ μ * draws F m 0 + 3 / Real.sqrt (Fintype.card V) := by
  have he := mean_error hn m h hv
  have hb (x : Graph V) : |(D x - μ) * F x| ≤ |D x - μ| := by
    rw [abs_mul,abs_of_nonneg (hf _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf1 _)
  rw [← draws_mul]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl he)
    rw [← draws_add]
    apply draws_le
    intro x
    linarith only [(abs_le.mp (hb x)).1]
  · refine le_trans ?_ (add_le_add le_rfl he)
    rw [← draws_add]
    apply draws_le
    intro x
    linarith only [(abs_le.mp (hb x)).2]


/-- Transfer a test from before a uniform insertion to after it, using the
fraction of isolated vertices and the fraction of oriented leaf edges. -/
lemma leaf_transport (hn : 2 ≤ Fintype.card V) (m : ℕ) {F : Graph V → ℝ}
    (h : ∀ x (e : Pair V), degree (incident e.val.1) x = 0 → F (e ::ₘ x) = F x) :
    draws (fun x => leafShare m x * F x) (m+1) 0 =
      draws (fun x => emptyShare x * F x) m 0 := by
  have he (x : Graph V) :
      leafShare m x * F x = (m+1:ℝ)⁻¹ * mark (fun y e => leaf y e * F y) x := by
    rw [leafShare,mul_assoc,mul_comm (leaves x),leaves,← mark_mul]
    congr 1
    apply mark_congr
    rintro y e rfl
    by_cases hd : degree (incident e.val.1) y = 0
    · rw [h y e hd,mul_comm]
    · simp [leaf,untouched,hd]
  simp only [he,draws_mul,draws_mark,avg_mul,mean_leaf hn]
  field_simp

lemma transport_step (hn : 2 ≤ Fintype.card V) (m : ℕ) {F : Graph V → ℝ}
    (hf : ∀ x, 0 ≤ F x) (hf1 : ∀ x, F x ≤ 1)
    (h : ∀ x (e : Pair V), degree (incident e.val.1) x = 0 → F (e ::ₘ x) = F x) :
    decay V ^ m * (draws F m 0 - draws F (m+1) 0) ≤ 6 / Real.sqrt (Fintype.card V) := by
  have hv := (share_second hn m).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 8) (by positivity)))
  have h₁ := (plug hn m (share_first hn m) hv hf hf1).1
  have h₂ := (plug hn (m+1) (leafShare_first hn m) (leafShare_second hn m) hf hf1).2
  rw [leaf_transport hn m h] at h₂
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma decay_bound {Γ : ℕ} (hn : 4 ≤ Fintype.card V) (hm : m ≤ Γ * Fintype.card V) :
    1 ≤ Real.exp (4*Γ) * decay V ^ m := by
  have hn' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : 0 < (Fintype.card V:ℝ) := by linarith
  have he : 1 ≤ Real.exp (4 / (Fintype.card V:ℝ)) * decay V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (decay_nn (by omega)))
    unfold decay
    field_simp
    linarith only [hn']
  have h := pow_le_pow_left₀ zero_le_one he m
  rw [one_pow,mul_pow,← Real.exp_natCast_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (decay_nn (by omega)) _))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [(by exact_mod_cast hm : (m:ℝ) ≤ Γ * (Fintype.card V:ℝ))]

end SparseColours.Occ
