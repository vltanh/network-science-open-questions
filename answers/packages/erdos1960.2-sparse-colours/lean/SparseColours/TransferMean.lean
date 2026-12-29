module

public import SparseColours.RateLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a b n m Γ q : ℕ} [NeZero q] {s K T u v : ℝ}
open Real (sqrt exp)

open Filter Topology

variable {V : Type} [Fintype V] {R r : ℕ}

lemma many_edges (hn : 2*Γ + 2 ≤ n) : Γ*n < n.choose 2 := by
  have hn' : (2:ℝ)*Γ + 1 < n := by exact_mod_cast (show 2*Γ+1 < n by omega)
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_choose_two,Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left hn' (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))]

lemma mean_full (q : ℕ) [NeZero q] (n r : ℕ) :
    meanAt q n r = simpleMean (Fin n) q r (lengthAll (Fin n)) := by
  rw [lengthAll,Fintype.card_fin]
  unfold meanAt simpleMean
  congr 1
  exact Subsingleton.elim _ _

lemma full_finite (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) :
    0 ≤ simpleMean V q r (lengthAll V) ∧
    simpleMean V q r (lengthAll V) ≤ (Fintype.card V:ℝ)^2 + 1 := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  unfold simpleMean
  refine ⟨avg_nonneg (fun ω => sum_nonneg fun _ _ => feasible_nonneg _ _ _), ?_⟩
  refine le_trans (avg_le (g:=fun _ => (Fintype.card V:ℝ)^2+1) ?_) (avg_const _).le
  intro ω
  refine (length_le (feasible_anti q r) 0 ω.val).trans ?_
  have hz : feasible q r (0 : Graph V) = 1 := by
    have h := opt_le q (0 : Graph V) (fun _ => 0)
    simp [cost] at h
    simp [feasible,h]
  rw [hz,mul_one,lengthAll]
  exact add_le_add (by exact_mod_cast Nat.choose_le_pow (Fintype.card V) 2) le_rfl

lemma mean_finite (q : ℕ) [NeZero q] (n r : ℕ) :
    0 ≤ meanAt q n r ∧ meanAt q n r ≤ (n:ℝ)^2 + 1 := by
  rw [mean_full]
  simpa only [Fintype.card_fin] using full_finite (Fin n) q r

lemma mean_jump (hq : 3 ≤ q) (hn : 2 ≤ Fintype.card V)
    (h : horizon q R * Fintype.card V < lengthAll V) (hr : r ≤ R*Fintype.card V) :
    let Γ := horizon q R
    let f := fun ω : Fin (Γ*Fintype.card V) → Pair V => total (feasible q r) 0 ω
    (avg f - avg (fullHit (V:=V) q r))^2 ≤ penalty Γ * (2 * variance f + 48) := by
  intro Γ f
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  have h₀ := tail_center q hn le_rfl h.le le_rfl r
  change avg (fun ω => (avg f - fullHit (V:=V) q r ω)^2) ≤ _ at h₀
  rw [centered] at h₀
  refine (le_add_of_nonneg_left (variance_nonneg _)).trans (h₀.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
  rw [mul_assoc]
  linarith only [ends_early q hq h hr]


lemma mean_compare (hq : 3 ≤ q) (R : ℕ) :
    let Γ := horizon q R
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 2*Γ + 2 ≤ n → ∀ r : ℕ, r ≤ R*n →
      |iidMean q Γ n r - meanAt q n r| ≤ D * sqrt n := by
  intro Γ
  obtain ⟨C,hC,hV⟩ := capped_variance Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  refine ⟨sqrt (penalty Γ * (2*C*Γ+48)),by positivity,?_⟩
  intro n hn r hr
  have hn' : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have ht : Γ * Fintype.card (Fin n) < lengthAll (Fin n) := by
    simpa [lengthAll] using many_edges hn
  have he := mean_jump hq hn' ht (r:=r) (by simpa)
  have hv := hV hn' q hq r (Γ*Fintype.card (Fin n)) le_rfl
  change (avg (fun ω : Fin (Γ*Fintype.card (Fin n)) → Pair (Fin n) => total (feasible q r) 0 ω) -
      simpleMean (Fin n) q r (lengthAll (Fin n)))^2 ≤ _ at he
  rw [Fintype.card_fin] at he hv
  rw [Nat.cast_mul] at hv
  rw [mean_full,← Real.sqrt_mul (by positivity),Real.le_sqrt (by positivity) (by positivity),
      sq_abs]
  rw [mul_assoc (penalty Γ)]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [hv,hn₀]

lemma budget_le (h : s ≤ R) (n : ℕ) : budget s n ≤ R*n := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma iid_threshold (hq : 3 ≤ q) {R : ℕ} (hs : 0 ≤ s) (hr : s ≤ R) :
    Tendsto (edgeRate q (horizon q R) s) atTop (𝓝 (threshold q s)) ∧
    Tendsto (fun n : ℕ => meanAt q n (budget s n) / n) atTop (𝓝 (threshold q s)) := by
  let Γ := horizon q R
  obtain ⟨C,_,hc⟩ := rate_limit hq Γ
  have hi := (hc s hs).1
  obtain ⟨D,_,hd⟩ := mean_compare hq R
  have ht := limit_sqrt (X:=fun n => iidMean q Γ n (budget s n))
    (Y:=fun n => meanAt q n (budget s n)) (C:=D) hi
    ((eventually_ge_atTop (2*Γ+2)).mono fun n hn => hd n hn _ (budget_le hr n))
  have he : threshold q s = liminf (edgeRate q Γ s) atTop := ht.limsup_eq
  rw [he]
  exact ⟨hi,ht⟩


lemma threshold_nn (hq : 3 ≤ q) (hs : 0 ≤ s) : 0 ≤ threshold q s := by
  obtain ⟨R,hR⟩ := exists_nat_ge s
  exact ge_of_tendsto (iid_threshold hq hs hR).1
    ((eventually_ge_atTop 2).mono fun n hn => (rate_bound _ _ _ hn).1)

lemma uniform_upper (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ n : ℕ,
      meanAt q n (budget s n) ≤ threshold q s * n + C * sqrt n + 1 := by
  let Γ := horizon q R
  let N := 2*Γ+12
  obtain ⟨C,hC,hc⟩ := rate_limit hq Γ
  obtain ⟨D,hD,hd⟩ := mean_compare hq R
  refine ⟨C+D+N^2,by positivity,?_⟩
  intro s hs hr n
  have h₀ := threshold_nn hq hs
  have ht := mul_nonneg h₀ (Nat.cast_nonneg (α:=ℝ) n)
  by_cases hn : N ≤ n
  · have h₁ : 12 ≤ n := by unfold N at hn; omega
    have h₂ : 2*Γ+2 ≤ n := by unfold N at hn; omega
    have hh := (hc s hs).2 n h₁
    have hl : liminf (edgeRate q Γ s) atTop = threshold q s := (iid_threshold hq hs hr).1.liminf_eq
    rw [hl,edgeRate,div_le_iff₀ (by positivity),add_mul,charge_mul] at hh
    have h₃ := (abs_le.mp (hd n h₂ _ (budget_le hr n))).1
    change -(D*sqrt n) ≤ iidMean q Γ n (budget s n) - _ at h₃
    linarith only [hh,h₃,mul_nonneg (sq_nonneg (N:ℝ)) (Real.sqrt_nonneg n)]
  by_cases hz : n = 0
  · simpa [hz] using (mean_finite q n (budget s n)).2
  have h₁ : (n:ℝ)^2 ≤ (N:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_not_ge hn) _
  have h₂ := mul_le_mul_of_nonneg_left (sqrtn_one (show 1 ≤ n by omega))
    (show 0 ≤ C+D+(N:ℝ)^2 by positivity)
  linarith only [hC,hD,h₁,h₂,ht,(mean_finite q n (budget s n)).2]

end SparseColours.Occ
