module

public import LatticeSeries.Coefficients

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace LatticeSeries

variable {V : Type}

/-- A Poisson survival probability controls its derivative. See `lem:scalar`. -/
theorem scalar (z : ℝ) (hz : 0 ≤ z) :
    (atom z)^2 ≤ 2 * (atom z - z * Real.exp (-z)) := by
  have h := Real.self_le_sinh_iff.mpr hz
  rw [Real.sinh_eq] at h
  have e : Real.exp z * Real.exp (-z) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold atom
  nlinarith only [e,mul_le_mul_of_nonneg_right h (Real.exp_pos (-z)).le]

/-- The weighted square dominates the square of the weighted mean. See `lem:dispersion`. -/
theorem dispersion (J : Finset ℕ) (w y : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (h : ∑ i ∈ J, w i = 1) :
    (∑ i ∈ J, w i * y i)^2 ≤ ∑ i ∈ J, w i * (y i)^2 := by
  let m := ∑ i ∈ J, w i * y i
  have h₁ : 0 ≤ ∑ i ∈ J, w i * (y i - m)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h₂ : (∑ i ∈ J, w i * (y i - m)^2) =
      ∑ i ∈ J, (w i * (y i)^2 - 2 * m * (w i * y i) + m^2 * w i) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [h₂,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,h] at h₁
  dsimp [m] at h₁
  linarith

/-- The Poisson derivative bound passes to mixtures. See `lem:curvature`. -/
theorem curvature (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    (mix J w t x)^2 ≤ 2 * (mix J w t x - x * rate J w t x) := by
  refine (dispersion J w (fun i => atom (t i * x)) hw h).trans ?_
  unfold mix rate
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  have b := mul_le_mul_of_nonneg_left
    (scalar (t i * x) (mul_nonneg (ht i hi) hx)) (hw i hi)
  linarith

/-- Finite Poisson mixtures have an explicit derivative. See `lem:diff`. -/
theorem diff (J : Finset ℕ) (w t : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (mix J w t) (rate J w t x) x := by
  unfold mix rate
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  unfold atom
  have h := (((hasDerivAt_id' x).const_mul (t i)).neg.exp).const_sub 1
  simpa [mul_comm] using h

end LatticeSeries
