module

public import LateClique.Deletion
public import LateClique.Correction

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}

def rankReserve (E U : EdgeSet k) (j : ℕ) :=
  rising k j (exponent E U) * tailProb E U j

def credit (E U : EdgeSet k) (j : ℕ) : ℝ :=
  if _h : U.Nonempty then
    rankReserve E U j / j + (2*k+2:ℝ) * ∑ p ∈ U.attach, credit E (U.erase p.1) j
  else rankReserve E U j / j
termination_by #U
decreasing_by
  rw [card_erase_of_mem p.2]
  have := card_pos.mpr _h
  omega

lemma credit_eq (E U : EdgeSet k) (j : ℕ) :
    credit E U j = rankReserve E U j / j + (2*k+2:ℝ) * ∑ p ∈ U, credit E (U.erase p) j := by
  rw [credit]
  split
  · rw [sum_attach U (fun p => credit E (U.erase p) j)]
  rename_i h
  simp [not_nonempty_iff_eq_empty.mp h]

lemma rankReserve_pos (he : Target d E) (hu : U ⊆ E) (j : ℕ) : 0 < rankReserve E U j :=
  mul_pos (rising_pos _ _ _) (tail_pos he hu _)

lemma credit_nonneg (he : Target d E) (hu : U ⊆ E) (j : ℕ) : 0 ≤ credit E U j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rw [credit_eq]
    apply add_nonneg (div_nonneg (rankReserve_pos he hu _).le (by positivity))
    exact mul_nonneg (by positivity)
      (sum_nonneg fun p hp => ih _ (erase_ssubset hp) ((erase_subset p U).trans hu))

lemma deletion_ratio (E : EdgeSet k) (hp : p ∈ U) (hj : 1 ≤ j) :
    rising k j (exponent E U) ≤
      (2*k+2:ℝ) * (2*(j:ℝ)-1) * rising k j (exponent E (U.erase p)) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hx : (exponent E U:ℝ) ≤ k := by exact_mod_cast (min_le_left _ _)
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hkj := mul_le_mul_of_nonneg_left hj' hk
  rcases exponent_step E hp with h|h
  · rw [h]
    exact le_mul_of_one_le_left (rising_pos _ _ _).le (by nlinarith)
  rw [h,rising_step,mul_comm _ (rising _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (rising_pos _ _ _).le
  rw [h] at hx
  push_cast at hx
  nlinarith

lemma rankReserve_branch (he : Target d E) (hu : U ⊆ E) (hp : p ∈ U) (hj : 1 ≤ j) :
    rising k j (exponent E U) * tailProb E (U.erase p) j / pairCount E U j ≤
      (2*k+2:ℝ) * rankReserve E (U.erase p) j / j := by
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ht := tail_pos he ((erase_subset p U).trans hu) j
  have h0 : outsidePairs j ≤ pairCount E U j :=
    le_trans (le_add_of_nonneg_right (by positivity)) (pair_lower _ _ _)
  rw [div_le_div_iff₀ (pair_pos hj E U) hj0,rankReserve]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (deletion_ratio E hp hj) ht.le) hj0.le) ?_
  have hr := rising_pos k j (exponent E (U.erase p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
  unfold outsidePairs
  exact le_of_eq (by ring)

lemma divide_sum {α : Type} (s : Finset α) (f : α → ℝ) (x : ℝ) :
    (∑ a ∈ s, f a) / x = ∑ a ∈ s, f a / x := by
  simp only [div_eq_mul_inv,sum_mul]

lemma rankReserve_step (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) (hj : 1 ≤ j) :
    rankReserve E U j ≤ rankReserve E U (j-1) +
      ∑ p ∈ U, rising k j (exponent E U) * tailProb E (U.erase p) j / pairCount E U j := by
  have ht := tail_pos he hu (j-1)
  have h := rising_on_support E (exponent_le hd he hu) hj
  rw [rankReserve,step_tail E U hj,← mul_div_assoc,mul_add,add_div,mul_sum,divide_sum]
  apply add_le_add_left
  rw [div_le_iff₀ (pair_pos hj E U),rankReserve,← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right h ht.le) (le_of_eq (by ring))

lemma rankReserve_gain (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) (hj : 1 ≤ j) :
    rankReserve E U j ≤ rankReserve E U (j-1) +
      (2*k+2:ℝ) * (∑ p ∈ U, rankReserve E (U.erase p) j) / j := by
  apply le_trans (rankReserve_step hd he hu hj)
  rw [mul_sum,divide_sum]
  exact add_le_add le_rfl (sum_le_sum fun p hp => rankReserve_branch he hu hp hj)

lemma credit_step (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E)
    (hj : 1 < j) :
    credit E U j + rankReserve E U j / j / (j-1:ℝ) ≤ credit E U (j-1) := by
  have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have h1 : 0 < (j:ℝ)-1 := by linarith
  have h2 : 0 < (j:ℝ) := by linarith
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hsum :
        (∑ p ∈ U, (credit E (U.erase p) j +
          rankReserve E (U.erase p) j / j / (j-1:ℝ))) ≤
        ∑ p ∈ U, credit E (U.erase p) (j-1) :=
      sum_le_sum fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu)
    rw [sum_add_distrib] at hsum
    simp only [div_eq_mul_inv,← sum_mul] at hsum
    rw [credit_eq,credit_eq E U (j-1),Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hc := div_le_div_of_nonneg_right (rankReserve_gain hd he hu hj.le) h1.le
    have hs := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2*k+2)
    have hi : rankReserve E U j / j + rankReserve E U j / j / (j-1:ℝ) =
        rankReserve E U j / (j-1:ℝ) := by field_simp; ring
    simp only [div_eq_mul_inv] at hi hc ⊢
    linarith

end LateClique
