module

public import MarkedSkeleton.Reciprocal

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace MarkedSkeleton


/-- Degree sums bound the order of a marked skeleton. See `lem:cap`. -/
theorem cap {r k v : ℕ} (M : Finset (Fin v)) (d : Fin v → ℕ)
    (hv : 0 < v) (hk : k + M.card ≤ r + 1) (hs : 2 ≤ k ∨ 0 < M.card)
    (hd : (∑ i, d i) = 2 * (v+k-1))
    (hm : 1 < v → ∀ i, 1 ≤ d i) (hu : ∀ i ∉ M, 3 ≤ d i) :
    (k, M.card, v) ∈ regular r := by
  have hv' : v ≤ max 1 (2*(k + M.card) - 2) := by
    by_cases h : 1 < v
    · have hl : ∑ _i : Fin v, 3 ≤
          ∑ i : Fin v, (d i + if i ∈ M then 2 else (0 : ℕ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · have := hm h i
          omega
        · exact (hu i (by assumption)).trans (by omega)
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem univ M (fun _ => 2), univ_inter,
        hd] at hl
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl
      omega
    · omega
  simp only [regular, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega, by omega⟩, hk, hs, hv, hv'⟩

open Polynomial

lemma cell_value {v k : ℕ} (hv : 0 < v) {z : ℚ} (hz : 1+z ≠ 0) :
    ((rooted z)^v / (1 - rooted z)^(v+k-1)) * (1+z)^2 =
      z^v * (1+z)^(k+1) := by
  have h : 1 - rooted z = 1/(1+z) := by
    unfold rooted
    field_simp
    ring
  have hp : (1+z)^(v+k-1) * (1+z)^2 = (1+z)^v * (1+z)^(k+1) := by
    rw [← pow_add, ← pow_add, show (v+k-1)+2 = v+(k+1) from by omega]
  rw [h, rooted, div_pow, div_pow, one_pow, div_div_eq_mul_div, div_one,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hz), mul_assoc, hp]
  ring

lemma assembled_eval (r : ℕ) (A : Index → ℚ) (z : ℚ) (hz : 1+z ≠ 0) :
    assembled r A z = (numerator r A).eval z / (1+z)^2 := by
  rw [eq_div_iff (pow_ne_zero _ hz), assembled, numerator,
    add_mul, Finset.sum_mul, eval_add, eval_finsetSum]
  congr 1
  · simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, rooted]
    field_simp
    ring
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp only [eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_one]
    rw [mul_assoc, cell_value (mem_filter.mp hx).2.2.2.1 hz]
    ring

lemma numerator_degree {r : ℕ} (hr : 0 < r) (A : Index → ℚ) :
    (numerator r A).natDegree ≤ 3*r+2 := by
  unfold numerator
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_X]
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C, natDegree_X_pow]
      omega
  · refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have h := (mem_filter.mp hx).2
    have hdeg : (1 + X : Polynomial ℚ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    refine natDegree_mul_le.trans (le_trans
      (Nat.add_le_add natDegree_mul_le (natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ hdeg))) ?_)
    rw [natDegree_C, natDegree_X_pow]
    omega

lemma at_neg_one (r : ℕ) (A : Index → ℚ) :
    (numerator r A).eval (-1) = -mass r 0 0 / 2 := by
  simp [numerator, eval_finsetSum]
  ring

/-- The numerator has bounded degree and a prescribed nonzero value at the pole. See `thm:cancellation`. -/
theorem cancellation {r : ℕ} (hr : 0 < r) (A : Index → ℚ) :
    (∀ z : ℚ, 1+z ≠ 0 → assembled r A z = (numerator r A).eval z / (1+z)^2) ∧
    (numerator r A).natDegree ≤ 3*r+2 ∧
    (numerator r A).eval (-1) = -mass r 0 0 / 2 ∧
    0 < (-1 : ℚ)^(r+1) * (numerator r A).eval (-1) := by
  refine ⟨assembled_eval r A, numerator_degree hr A, at_neg_one r A, ?_⟩
  rw [at_neg_one]
  have h := alternating (m := r+1) (by omega)
  unfold shifted at h
  simp only [mass, pow_zero, mul_one, Nat.sub_zero]
  linarith

end MarkedSkeleton
