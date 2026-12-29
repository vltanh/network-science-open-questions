module

public import LateClique.Allowance

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma scaled_step (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (hj : 1 ≤ j) :
    scaled E j = scaled E (j-1) +
      rising 0 j k * (∑ p ∈ E, tailProb E (E.erase p) j) / pairCount E E j := by
  rw [scaled,step_tail E E hj,← mul_div_assoc,mul_add,add_div]
  congr 1
  rw [← mul_assoc,rising_top hk hd he hj]
  have := pair_pos hj E E
  unfold scaled
  field_simp

lemma scaled_strict (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) :
    StrictMono (scaled E) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [scaled_step hk hd he (show 1 ≤ j+1 by omega),Nat.add_sub_cancel]
  apply lt_add_of_pos_right
  exact div_pos (mul_pos (rising_pos _ _ _) (sum_pos
    (fun p _ => tail_pos he (erase_subset p E) _) (he.nonempty hd hk)))
    (pair_pos (by omega) _ _)

lemma scaled_child (hd : 3 ≤ d) (he : Target d E) (hp : p ∈ E) (hJ : 1 ≤ J) (hj : J < j) :
    rising 0 j k * tailProb E (E.erase p) j / pairCount E E j ≤
      (allowance d J E (E.erase p) (j-1) - allowance d J E (E.erase p) j)/2 := by
  have hj1 : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have hl := allowance_step hd he (erase_subset p E) hJ hj
  have hq : charge d E (E.erase p) j / j / (j-1:ℝ) ≤
      allowance d J E (E.erase p) (j-1) - allowance d J E (E.erase p) j := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hq (by norm_num))
  have h1 : 0 < (j:ℝ) := by linarith
  have h2 : 0 < (j:ℝ)-1 := by linarith
  have hpair : (j:ℝ) * ((j-1:ℝ)*2) ≤ pairCount E E j := by
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (by positivity)) (pair_lower _ _ _))
    unfold outsidePairs
    push_cast
    nlinarith
  rw [div_div,div_div,charge,layer_child hd he hp]
  have hp' := tail_pos he (erase_subset p E) j
  exact div_le_div₀ (mul_nonneg (rising_pos _ _ _).le hp'.le)
    (mul_le_mul_of_nonneg_right (rising_order (Nat.zero_le k) j k) hp'.le)
    (by positivity) hpair

lemma error_nonneg (he : Target d E) (J j : ℕ) : 0 ≤ tailError d J E j :=
  div_nonneg (sum_nonneg fun p _ => allowance_nonneg he (erase_subset p E) J j) (by norm_num)

lemma enclosure_step (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    (hJ : 1 ≤ J) (hj : J < j) :
    scaled E j + tailError d J E j ≤ scaled E (j-1) + tailError d J E (j-1) := by
  have hsum := sum_le_sum (s := E) fun p hp => scaled_child hd he hp hJ hj
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_sub_distrib] at hsum
  rw [scaled_step hk (by omega : 1 ≤ d) he (by omega : 1 ≤ j)]
  simp only [tailError,div_eq_mul_inv]
  linarith

lemma enclosing (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (hJ : 1 ≤ J) (j : ℕ) :
    scaled E j ≤ scaled E J + tailError d J E J := by
  rcases le_total j J with hj|hj
  · exact (scaled_strict hk (by omega : 1 ≤ d) he).monotone hj |>.trans
      (le_add_of_nonneg_right (error_nonneg he J J))
  apply le_trans (le_add_of_nonneg_right (error_nonneg he J j))
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have h := enclosure_step hk hd he hJ (show J < j+1 by omega)
    rw [Nat.add_sub_cancel] at h
    exact h.trans ih

end LateClique
