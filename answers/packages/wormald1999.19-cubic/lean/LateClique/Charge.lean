module

public import LateClique.Rising

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma factor_pos (d k J e : ℕ) : 0 < factor d k J e := by
  unfold factor
  split <;> positivity

lemma factor_le (d k e : ℕ) {J H : ℕ} (h : J ≤ H) :
    factor d k H e ≤ factor d k J e := by
  have hh : (J:ℝ) ≤ H := by exact_mod_cast h
  unfold factor
  split
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  field_simp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (layer d e))]

lemma rising_layer (hd : 3 ≤ d) (hj : J < j) (k e : ℕ) :
    rising k j (layer d e) ≤
      factor d k J e * (2*(j:ℝ)-1) * rising k j (layer d (e-1)) := by
  have hh : (J:ℝ)+1 ≤ j := by exact_mod_cast hj
  unfold factor
  split
  · rename_i h
    rw [h]
    have h1 : 1 ≤ 1/(2*(J:ℝ)+1) * (2*(j:ℝ)-1) := by
      field_simp
      linarith
    exact le_mul_of_one_le_left (rising_pos _ _ _).le h1
  · rename_i h
    have hm := layer_mono (by omega : 1 ≤ d) (Nat.sub_le e 1)
    have hs := layer_step hd e
    have hr : layer d e = layer d (e-1) + 1 := by omega
    conv_lhs => rw [hr,rising_step]
    rw [mul_comm _ (rising _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (rising_pos _ _ _).le
    rw [hr]
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (layer d (e-1)))]

lemma charge_pos (d j : ℕ) (he : Target d E) (hu : U ⊆ E) :
    0 < charge d E U j :=
  mul_pos (rising_pos _ _ _) (tail_pos he hu _)

lemma child_gain (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) (hp : p ∈ U) (hj : J < j) :
    rising k j (layer d #U) * tailProb E (U.erase p) j / pairCount E U j ≤
      factor d k J #U * charge d E (U.erase p) j / j := by
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ht := tail_pos he ((erase_subset p U).trans hu) j
  have h := rising_layer hd hj k #U
  have h0 : outsidePairs j ≤ pairCount E U j :=
    le_trans (le_add_of_nonneg_right (by positivity)) (pair_lower _ _ _)
  rw [div_le_div_iff₀ (pair_pos (by omega : 1 ≤ j) E U) hj0,charge,card_erase_of_mem hp]
  have hf := factor_pos d k J #U
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ht.le) hj0.le) ?_
  have h1 := rising_pos k j (layer d (#U-1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
  unfold outsidePairs
  exact le_of_eq (by ring)

lemma charge_step (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) (hj : J < j) :
    charge d E U j ≤ charge d E U (j-1) +
      factor d k J #U * (∑ p ∈ U, charge d E (U.erase p) j) / j := by
  have hj1 : 1 ≤ j := by omega
  have ht := tail_pos he hu (j-1)
  have h := rising_below (by omega : 1 ≤ d) he hu hj1
  rw [charge,step_tail E U hj1,← mul_div_assoc,mul_add,add_div]
  apply add_le_add
  · rw [div_le_iff₀ (pair_pos hj1 E U),charge,← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right h ht.le) (le_of_eq (by ring))
  · simp only [mul_sum,div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun p hp => by simpa only [div_eq_mul_inv] using child_gain hd he hu hp hj

end LateClique
