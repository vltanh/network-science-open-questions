module

public import CutSearch.Search

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutSearch



/-- The probability difference factors into a sum and a difference. See `lem:product`. -/
theorem discrepancy (n p q a c : ℝ) (ha : a^2 = p*(1-q)) (hc : c^2 = q*(1-p)) :
    n*(p-q)/2 = n*(a-c)*(a+c)/2 := by
  have h : p-q = (a-c)*(a+c) := by linarith
  rw [h]
  ring

/-- Every intermediate edge law has bounded variance. See `lem:variance`. -/
theorem variances (p q a v : ℝ) (ha : a^2 = p*(1-q)) (hq : q ≤ v)
    (hp : v ≤ p) (hv : 0 ≤ v) (hf : v ≤ 1) : v*(1-v) ≤ a^2 := by
  rw [ha]
  exact mul_le_mul hp (by linarith) (by linarith) (hv.trans hp)

/-- Signal controls both the separation and its variance normalization. See `lem:signal`. -/
theorem score (n a c : ℝ) (hn : 0 ≤ n) (hc : 0 ≤ c) (ha : c ≤ a) :
    signal n a c ≤ n*(a-c)*(a+c)/2 ∧
    signal n a c * (n*a^2) ≤ 2*(n*(a-c)*(a+c)/2)^2 := by
  unfold signal
  constructor
  · have h : a-c ≤ a+c := by linarith
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hn (sub_nonneg.mpr ha))]
  · have h : a^2 ≤ (a+c)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n*(a-c)))]

/-- A tilted pair of Bernoulli factors has a squared remainder. See `lem:factor`. -/
theorem factor (p q a c u : ℝ) (ha : a^2 = p*(1-q)) (hc : c^2 = q*(1-p))
    (hu : 0 < u) :
    (1-p+p*u)*(1-q+q/u) = 1-(a-c)^2+(a*u-c)^2/u := by
  have he : (p*(1-q)) = a^2 := ha.symm
  have hf : (q*(1-p)) = c^2 := hc.symm
  field_simp
  linarith [congrArg (fun w : ℝ => w*u) he, congrArg (fun w : ℝ => w*u^2) he,
    congrArg (fun w : ℝ => w*u) hf]

/-- Clipping the optimal tilt has small cost. See `lem:clip`. -/
theorem clipped (a c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u)
    (hv : u ≤ 1) (h : c ≤ a*u) : (a*u-c)^2/u ≤ u*(a-c)^2 := by
  apply (div_le_iff₀ hu).mpr
  have hs : a*u-c ≤ u*(a-c) := by nlinarith
  have hx : 0 ≤ a*u-c := sub_nonneg.mpr h
  nlinarith [mul_le_mul hs hs hx (hx.trans hs)]

/-- The exchanged vertices determine equally many pairs in each direction. See `lem:pairs`. -/
theorem cutPairs (n k : ℝ) :
    2*(k/2)*(n/2-k/2) = k*(n-k)/2 := by
  ring

/-- The signal dominates a squared density difference. See `lem:density`. -/
theorem densityBound (p q a c : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hac : a^2 = p*(1-q))
    (hcc : c^2 = q*(1-p)) (hc : 0 ≤ c) (hd : c ≤ a) :
    (p-q)^2 ≤ 4*p*(a-c)^2 := by
  have he : p-q = (a-c)*(a+c) := by linarith
  rw [he, mul_pow]
  have h : (a+c)^2 ≤ 4*p := by nlinarith [mul_nonneg hp hq]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (a-c))]

/-- Majority rounding contracts a small error set. See `lem:contract`. -/
theorem contract (e f t : ℝ) (ht : 0 < t) (hf : 0 ≤ f)
    (h : (t*f/4)^2 ≤ (t/50)^2*e*f) : 4*f ≤ e ∨ f = 0 := by
  by_cases hf' : f = 0
  · exact Or.inr hf'
  left
  have hf₁ : 0 < f := lt_of_le_of_ne hf (Ne.symm hf')
  apply le_of_mul_le_mul_left _ (show 0 < t^2*f by positivity)
  linarith [mul_nonneg (sq_nonneg t) (sq_nonneg f)]

/-- A restricted quadratic form bound certifies strict optimality. See `thm:certificate`. -/
theorem certificate {I : Type} (V : Finset I) (x y z ax ay az D : I → ℝ)
    (r a b : ℝ) (hab : b < a)
    (hx : ∀ i ∈ V, (x i)^2 = 1) (hy : ∀ i ∈ V, (y i)^2 = 1)
    (hs : ∀ i ∈ V, D i * x i = ax i)
    (hz : ∀ i ∈ V, y i = z i + r*x i)
    (hl : ∀ i ∈ V, ay i = az i + r*ax i)
    (hm : ∀ i ∈ V, a ≤ D i)
    (hsym : ∑ i ∈ V, x i * az i = ∑ i ∈ V, z i * ax i)
    (hb : ∑ i ∈ V, z i * az i ≤ b * ∑ i ∈ V, (z i)^2)
    (hp : 0 < ∑ i ∈ V, (z i)^2) :
    ∑ i ∈ V, y i * ay i < ∑ i ∈ V, x i * ax i := by
  have hi (i : I) (h : i ∈ V) :
      x i * ax i - y i * ay i =
      D i*(z i)^2 - z i*az i - r*(x i*az i-z i*ax i) := by
    have he : D i * (x i)^2 = D i * (y i)^2 := by rw [hx i h, hy i h]
    rw [hz i h] at he
    rw [hl i h, hz i h, ← hs i h]
    linarith
  have hsum := Finset.sum_congr (rfl : V = V) hi
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsym, sub_self, mul_zero, sub_zero] at hsum
  have hm' : a * ∑ i ∈ V, (z i)^2 ≤ ∑ i ∈ V, D i * (z i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_right (hm i h) (sq_nonneg _)
  linarith [mul_lt_mul_of_pos_right hab hp]

end CutSearch
