module

public import CubicOrbits.Counting

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicOrbits



/-- The local probabilities sum to one. See `lem:branch`. -/
theorem branch (r w : ℕ → ℚ) (s : Finset ℕ) (h : Weight r w s ≠ 0) :
    (∑ i ∈ s, r i*w i / Weight r w s) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ h

/-- Splitting a chosen branch uniformly cancels its multiplicities. See `lem:refine`. -/
theorem refined (r w : ℕ → ℚ) (s : Finset ℕ) (i : ℕ)
    (hr : r i ≠ 0) (hw : w i ≠ 0) :
    (r i*w i / Weight r w s) / r i / w i = 1 / Weight r w s := by
  by_cases h : Weight r w s = 0
  · simp [h]
  field_simp

/-- Conditional suffix ratios telescope along the selected path. See `lem:chain`. -/
theorem telescope (w q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) :
    chain w q n = (∏ i ∈ range n, w i) * q n / q 0 := by
  induction n with
  | zero => simpa [chain] using (div_self (hq 0 (by omega))).symm
  | succ n ih =>
    specialize ih fun i hi => hq i (by omega)
    have h₀ := hq 0 (by omega)
    have hn := hq n (by omega)
    unfold chain at *
    rw [prod_range_succ, ih, prod_range_succ]
    field_simp

/-- Summing the auxiliary namings gives the representative fixed-pair weight. See `thm:path`. -/
theorem pathLaw (d m q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) (ht : q n = 1)
    (hm : (∏ i ∈ range n, m i) ≠ 0) :
    (∏ i ∈ range n, m i) * chain (fun i => 1 / (d i * m i)) q n =
      1 / (q 0 * ∏ i ∈ range n, d i) := by
  rw [telescope _ q n hq, ht, prod_div_distrib, prod_mul_distrib, prod_const_one]
  by_cases hd : (∏ i ∈ range n, d i) = 0
  · simp [hd]
  have h₀ := hq 0 (by omega)
  field_simp

end CubicOrbits
