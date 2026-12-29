module

public import ColorForest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ColorForest



/-- Successive independent thinning gives the training probability. See `lem:thin`. -/
theorem thin (p q u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    p * (u/p) * (q/u) = q := by
  field_simp

/-- A pointwise bound and a mass bound control a squared norm. See `lem:norm`. -/
theorem sumNorm {I : Type} (S : Finset I) (a b : I → ℝ)
    (k l : ℝ) (hk : ∑ i ∈ S, |a i| ≤ k)
    (hl : ∀ i ∈ S, |a i| ≤ l) (hb : ∀ i ∈ S, |b i| ≤ |a i|)
    (h : 0 ≤ l) : ∑ i ∈ S, (b i)^2 ≤ l*k := by
  calc
    _ ≤ ∑ i ∈ S, l * |a i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sq_abs, pow_two]
      exact mul_le_mul ((hb i hi).trans (hl i hi)) (hb i hi) (abs_nonneg _) h
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hk h

/-- Radial truncation has a quadratic loss bound. See `lem:clip`. -/
theorem clipLoss (x : ℝ) : max (x-4) 0 ≤ x^2/16 := by
  apply max_le
  · nlinarith [sq_nonneg (x-8)]
  · positivity

/-- The calibration parameter lies in the grid interval. See `lem:calibrate`. -/
theorem calibrate (m : ℝ) (h : |m-1| ≤ 1/4) :
    0 < 3/(100*m) ∧ 3/(100*m) ≤ 1/20 := by
  have hm : 0 < m := by linarith [(abs_le.mp h).1]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 100*m)).mpr
    linarith [(abs_le.mp h).1]

/-- A label and weight profile has the stated total intensity. See `lem:rates`. -/
theorem rates (c a b : ℝ) :
    c*b + 2*c*(a+b/2) = 2*c*(a+b) := by
  ring

/-- The score order statistic partitions into the two distinguished cases. See `lem:gap`. -/
theorem gapMass (x y u v r s : ℝ) :
    x*((v+s)^2 - s^2) + 2*y*((u+r)*(v+s) - r*s)
      = x*v*(v+2*s) + 2*y*(u*(v+s)+v*r) := by
  ring

/-- The error term contracts in the warning regime. See `lem:warning`. -/
theorem warning (u v : ℝ) (hv : 0 ≤ v)
    (h : 1-u ≤ (291/100)*v) :
    2*(9/100)*(1-u) ≤ (53/100)*v := by
  linarith

/-- At a weighted gate each erroneous unit needs a distinct input charge. See `thm:support`. -/
theorem support {I C : Type} [DecidableEq C] (U : Finset I)
    (a b : C) (sigma label : I → C) (w cost : I → ℕ) (r : ℕ)
    (h : ∀ i ∈ U, sigma i ≠ a)
    (hs : ∀ i ∈ U, wrong (sigma i) (label i) (w i) ≤ cost i)
    (hr : b ≠ a → r ≤ ∑ i ∈ U, if label i = a then w i else 0) :
    wrong a b r ≤ ∑ i ∈ U, cost i := by
  unfold wrong
  split
  · exact Nat.zero_le _
  · rename_i hne
    apply le_trans (hr hne)
    apply Finset.sum_le_sum
    intro i hi
    split
    · rename_i hal
      have hne' : label i ≠ sigma i := hal ▸ (h i hi).symm
      simpa [wrong, hne'] using hs i hi
    · exact Nat.zero_le _

/-- The total ordered pair mass is at most the squared bound. See `lem:pairs`. -/
theorem pairs {I : Type} (V : Finset I) (f : I → ℝ) (d : ℝ)
    (h : ∀ i ∈ V, 0 ≤ f i) (hs : ∑ i ∈ V, f i ≤ d) :
    (∑ i ∈ V, ∑ j ∈ V, f i*f j) ≤ d^2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hp := Finset.sum_nonneg h
  rw [pow_two]
  exact mul_le_mul hs hs hp (hp.trans hs)

/-- A block preserves the signal and squares the rescaled error. See `lem:block`. -/
theorem block (x y z : ℝ) (hx : 0 ≤ x) (hy : y ≤ 10^31*x^2)
    (hz : z ≥ 8286/10000 - 2*10^15*x) (hx' : x ≤ 1/10^45) :
    10^31*y ≤ (10^31*x)^2 ∧ y ≤ 1/10^45 ∧ z ≥ 8285/10000 := by
  have x₂ := mul_le_mul hx' hx' hx (by positivity)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ColorForest
