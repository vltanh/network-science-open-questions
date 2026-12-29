module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

/-- The potential guarantees the required disjoint density. See `lem:penalty`. -/
theorem penalty (s t c e x y f : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < f - 51*e/200 * (c*x/s + y/(c*t))) :
    51/100 * (e / Real.sqrt (s*t)) * Real.sqrt (x*y) < f := by
  have hm : 2 * (Real.sqrt (x*y) / Real.sqrt (s*t)) ≤ c*x/s + y/(c*t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hxy : x*y/(s*t) = c*x/s*(y/(c*t)) := by field_simp
    rw [hxy]
    linarith only [sq_nonneg (c*x/s - y/(c*t))]
  simp only [div_eq_mul_inv] at hu hm ⊢
  linarith only [hu, mul_le_mul_of_nonneg_left hm he]

/-- A finite mixture of sufficiently profitable trials has a profitable deterministic realization.
See `lem:trial`. -/
theorem trial (I : Type) [Fintype I] (a gain cost value : I → ℝ)
    (e : ℝ) (he : 1 ≤ e) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hg : 51001/400000 * (e-1/1000000) ≤ ∑ i, a i*gain i)
    (hc : ∑ i, a i*cost i ≤ 1/2)
    (hv : ∀ i, gain i - 51*e/200 * cost i - 1/1000000 ≤ value i) :
    ∃ i, 0 < value i := by
  by_contra! h
  have H : ∑ i, a i*gain i ≤ ∑ i, (51*e/200 * (a i*cost i) + a i*(1/1000000)) := by
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (show gain i ≤ 51*e/200 * cost i + 1/1000000
      by linarith only [h i,hv i]) (ha i)]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hs] at H
  linarith only [he,hg,H,mul_le_mul_of_nonneg_left hc (show 0 ≤ e by linarith)]

/-- Conditional choice with errors in averaging and in the evaluation of candidates.
See `lem:conditional`. -/
theorem conditional (I : Type) [Fintype I] (a exactValue estimate : I → ℝ)
    (v ε δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hv : v - ε ≤ ∑ i, a i * exactValue i)
    (he : ∀ i, |exactValue i - estimate i| ≤ δ)
    (j : I) (hj : ∀ i, estimate i ≤ estimate j) :
    v - ε - 2*δ ≤ exactValue j := by
  have h : ∑ i, a i * exactValue i ≤ ∑ i, a i * (exactValue j + 2*δ) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (ha i)
    linarith only [(abs_le.mp (he i)).2, (abs_le.mp (he j)).1, hj i]
  rw [← sum_mul, hs, one_mul] at h
  linarith

end DisjointDensity
