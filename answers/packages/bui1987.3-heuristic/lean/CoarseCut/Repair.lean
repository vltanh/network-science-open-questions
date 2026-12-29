module

public import CoarseCut.Matching

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CoarseCut



/-- Uniform rebalancing does not decrease the expected oriented distance. See `lem:mean`. -/
theorem meanRange (E j n : ℝ) (hj : 0 ≤ j) (hn : 0 < n)
    (hb : E ≤ n) : E ≤ expected E j n ∧ expected E j n ≤ n := by
  have h : 0 < n+j := by linarith
  unfold expected
  constructor
  · have hp := div_nonneg (mul_nonneg hj (sub_nonneg.mpr hb)) h.le
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ h]
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hb)]

/-- Rebalancing by removing errors and nonerrors has an exact distance formula. See `lem:finish`. -/
theorem adjust (x y h : ℤ) : finish (x+y) (x-y) h = 2*x-2*h := by
  unfold finish
  ring

/-- Saturation at paired vertices forces many vertices of internal degree at most one. See `lem:leaves`. -/
theorem leaves (r p e v i h l z : ℤ)
    (hs : r+p = v) (hi : 2*e ≥ 2*v - l - i + h)
    (ho : 2*e ≤ 2*v + 2*z)
    (ht : h ≥ 2*p-z) (hc : 4*p ≥ r-z) (he : i ≤ z) (hz : 0 ≤ z) :
    2*v ≤ 5*l+22*z := by
  rcases hz.eq_or_lt with h₀ | h₀ <;> omega

/-- A nearly saturated sparse set admits few additions with two prior neighbors. See `lem:growth`. -/
theorem growth (e r a z : ℤ)
    (hi : r-z+2*a ≤ e) (ho : e ≤ r+a+z) : a ≤ 2*z := by
  omega

/-- A prefix shorter than the prescribed fraction leaves candidates on both sides. See `lem:pass`. -/
theorem startPass (t z k : ℤ) (ht : 0 < t) (hz : 0 ≤ z)
    (hk : 5*k < 2*t-10*z) : 0 < t-z-2*k ∧ 5*(k+z) < 2*t := by
  omega

/-- A nonadjacent isolated error and leaf give a gain of at least four. See `lem:gain`. -/
theorem improve (x y e : ℤ) (hx : 3 ≤ x) (hy : 2 ≤ y) (he : e = 0) :
    4 ≤ pairGain x y e := by
  unfold pairGain gain
  omega

/-- A competing optimal swap must realize both individual maxima with no adjacency. See `lem:swap`. -/
theorem leafSwap (x y e u v f : ℤ)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (he : e = 0)
    (hu : u ≤ x) (hv : v ≤ y) (hf : 0 ≤ f)
    (hg : pairGain x y e ≤ pairGain u v f) :
    0 < pairGain u v f ∧ u = x ∧ v = y ∧ f = 0 := by
  unfold pairGain gain at *
  omega

/-- The quadratic cost determines the allowed cubic gains at low temperature. See `lem:cold`. -/
theorem cold (a h j : ℤ) (ha : 0 ≤ a) (hb : a ≤ 2)
    (hj : j = -3 ∨ j = -1 ∨ j = 1 ∨ j = 3) :
    (cost (a+1) (h-j) < cost a h ↔ (a = 0 ∧ 0 < j) ∨ (a = 1 ∧ j = 3)) ∧
    (cost (a-1) (h-j) < cost a h ↔ (a ≤ 1 ∧ 0 < j) ∨ (a = 2 ∧ -1 ≤ j)) ∧
    cost (a+1) (h-j) ≠ cost a h ∧ cost (a-1) (h-j) ≠ cost a h := by
  unfold cost
  have hs : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases hs with h | h | h <;> subst a <;> norm_num <;> omega

end CoarseCut
