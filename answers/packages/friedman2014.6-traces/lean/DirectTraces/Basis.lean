module

public import DirectTraces.Spacing

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

private theorem atOrigin (z : ℂ) (a : ℝ) (ha : 0 < a) :
    ‖(Lagrange.basisDivisor 0 (a:ℂ)⁻¹).eval z‖ = ‖1 - (a:ℂ) * z‖ := by
  have hx : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [Lagrange.basisDivisor, Polynomial.eval_C_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  field_simp
  ring

private theorem fromOrigin (z : ℂ) (a : ℝ) (ha : 0 < a) :
    ‖(Lagrange.basisDivisor (a:ℂ)⁻¹ 0).eval z‖ = a * ‖z‖ := by
  simp [Lagrange.basisDivisor, Complex.norm_real, abs_of_pos ha]

private theorem betweenSamples (z : ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ‖(Lagrange.basisDivisor (a:ℂ)⁻¹ (b:ℂ)⁻¹).eval z‖ =
      a / |a-b| * ‖1 - (b:ℂ) * z‖ := by
  have hx := Complex.ofReal_ne_zero.mpr ha.ne'
  have hy := Complex.ofReal_ne_zero.mpr hb.ne'
  have hz : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hne)
  have heq : (Lagrange.basisDivisor (a:ℂ)⁻¹ (b:ℂ)⁻¹).eval z =
      (a:ℂ) / ((a:ℂ)-b) * (1 - (b:ℂ) * z) := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_C_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [inv_sub_inv hx hy]
    have hz' := neg_ne_zero.mpr hz
    rw [neg_sub] at hz'
    field_simp
    ring
  rw [heq, norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]

private theorem smallProduct {d : ℕ} {n : ℕ → ℝ} {z : ℂ}
    (hg : Grid d n) (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1)
    (s : Finset ℕ) (hs : s ⊆ nodes d) :
    (∏ j ∈ s, ‖1 - (n j:ℂ) * z‖) ≤ Real.exp 1 := by
  calc
    _ ≤ ∏ j ∈ s, Real.exp (‖z‖ * n j) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hg.1 j (hs hj)),
        mul_comm, add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      apply Real.exp_le_exp.mpr
      apply le_trans _ hz
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hs
        (fun j hj _ => (hg.1 j hj).le)).trans hg.2.2.1

theorem zeroOutside (d : ℕ) : 0 ∉ nodes d := by simp [nodes]

private theorem zeroBasis {d : ℕ} {n : ℕ → ℝ} {z : ℂ}
    (hg : Grid d n) (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) :
    ‖(Lagrange.basis (insert 0 (nodes d)) (point n) 0).eval z‖ ≤ Real.exp 1 := by
  rw [Lagrange.basis, erase_insert (zeroOutside d), Polynomial.eval_prod, norm_prod]
  refine le_trans (le_of_eq ?_) (smallProduct hg hz (nodes d) (Subset.refl _))
  apply prod_congr rfl
  intro j hj
  simp only [point, ite_eq_right (nodeBounds hj).1.ne']
  exact atOrigin z _ (hg.1 j hj)

private theorem positiveBasis {d i : ℕ} {n : ℕ → ℝ} {z : ℂ}
    (hg : Grid d n) (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) (hi : i ∈ nodes d) :
    ‖(Lagrange.basis (insert 0 (nodes d)) (point n) i).eval z‖ ≤
        2 * Real.exp 1 * (‖z‖ * n i) := by
  have hzero : 0 ∉ (nodes d).erase i := by
    exact fun h => zeroOutside d (mem_erase.mp h).2
  have hi₀ := (nodeBounds hi).1.ne'
  have hprod :
      (∏ j ∈ (nodes d).erase i, ‖(Lagrange.basisDivisor (point n i) (point n j)).eval z‖) =
        weight d n i * ∏ j ∈ (nodes d).erase i, ‖1 - (n j:ℂ) * z‖ := by
    rw [weight, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    simp only [point, ite_eq_right hi₀, ite_eq_right (nodeBounds hj').1.ne']
    exact betweenSamples z _ _ (hg.1 i hi) (hg.1 j hj') (fun h => hne (hg.2.1 hi hj' h).symm)
  rw [Lagrange.basis, erase_insert_of_ne hi₀.symm, Polynomial.eval_prod, norm_prod,
    prod_insert hzero, hprod]
  have hbase :
      ‖(Lagrange.basisDivisor (point n i) (point n 0)).eval z‖ = n i * ‖z‖ := by
    simp only [point, ite_eq_right hi₀]
    exact fromOrigin z _ (hg.1 i hi)
  rw [hbase, mul_comm (n i), mul_comm (‖z‖ * n i)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (hg.1 i hi).le)
  exact mul_le_mul (hg.2.2.2 i hi) (smallProduct hg hz _ (erase_subset _ _))
    (prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)

/-- Total variation bound for the interpolation formula. See `lem:basis`. -/
theorem basisBound (d : ℕ) (n : ℕ → ℝ) (z : ℂ) (hg : Grid d n)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) :
    (∑ i ∈ insert 0 (nodes d),
      ‖(Lagrange.basis (insert 0 (nodes d)) (point n) i).eval z‖) ≤ 3 * Real.exp 1 := by
  rw [sum_insert (zeroOutside d)]
  refine (add_le_add (zeroBasis hg hz)
    (sum_le_sum fun i hi => positiveBasis hg hz hi)).trans ?_
  rw [← mul_sum, ← mul_sum]
  have h := (mul_le_mul_of_nonneg_left hg.2.2.1 (norm_nonneg z)).trans hz
  nlinarith [Real.exp_pos 1]

end DirectTraces
