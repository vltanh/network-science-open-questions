module

public import RankTilt.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- A term of the shifted exponential generating series. -/
def coefficient (k : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  z^n / ((Nat.factorial n : ℝ) * Nat.factorial (n+k))

private theorem coeff_le (k : ℕ) {x y : ℝ} (h : |x| ≤ y) (n : ℕ) :
    ‖coefficient k x n‖ ≤ y^n / Nat.factorial n := by
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk : 1 ≤ ((n+k).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rw [coefficient, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (show 0 < (n.factorial : ℝ) * (n+k).factorial by positivity)]
  exact (div_le_div_of_nonneg_left (by positivity) hp (le_mul_of_one_le_right hp.le hk)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) h n) hp.le)

theorem coeffSum (k : ℕ) (x : ℝ) : HasSum (coefficient k x) (series k x) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) (coeff_le k le_rfl)).hasSum

theorem coeff_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ coefficient k x n := by
  unfold coefficient
  positivity

theorem series_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < series k x := by
  apply (coeffSum k x).summable.tsum_pos (coeff_nonneg k hx) 0
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simpa [coefficient] using inv_pos.mpr hk

theorem series_zero (k : ℕ) : series k 0 = 1 / k.factorial := by
  change (∑' n, coefficient k 0 n) = _
  rw [tsum_eq_single 0 (by intro i hi; simp [coefficient, zero_pow hi])]
  simp [coefficient]

theorem series_one_le {x : ℝ} (hx : 0 ≤ x) : 1 ≤ series 0 x := by
  have h := (coeffSum 0 x).summable.sum_le_tsum (range 1) (fun n _ => coeff_nonneg 0 hx n)
  rw [(coeffSum 0 x).tsum_eq] at h
  simpa only [sum_range_one, show coefficient 0 x 0 = 1 by simp [coefficient]] using h

private theorem coeffDeriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => coefficient k y (n+1)) (coefficient (k+1) x n) x := by
  have h := (hasDerivAt_pow (n+1) x).div_const
    ((Nat.factorial (n+1) : ℝ) * Nat.factorial (n+1+k))
  convert h using 1
  · rfl
  unfold coefficient
  rw [Nat.add_sub_cancel, show n+1+k = n+(k+1) by omega, Nat.factorial_succ n]
  push_cast
  field_simp

/-- Differentiating shifts the index by one. -/
theorem seriesDerivative (k : ℕ) (z : ℝ) :
    HasDerivAt (series k) (series (k+1) z) z := by
  let I := Set.Ioo (-(|z|+1)) (|z|+1)
  have hz : z ∈ I := abs_lt.mp (by linarith)
  let g := fun n t => coefficient k t (n+1)
  have h : HasDerivAt (fun t => ∑' n, g n t) (series (k+1) z) z :=
    hasDerivAt_tsum_of_isPreconnected (g := g) (g' := fun n t => coefficient (k+1) t n)
      (Real.summable_pow_div_factorial (|z|+1)) isOpen_Ioo isPreconnected_Ioo
      (fun n t _ => coeffDeriv k n t)
      (fun n t ht => coeff_le (k+1) (abs_lt.mpr ht).le n)
      hz ((summable_nat_add_iff 1).mpr (coeffSum k z).summable) hz
  have hconst : series k = fun t => coefficient k z 0 + ∑' n, g n t := by
    funext t
    change (∑' n, coefficient k t n) = _
    rw [(coeffSum k t).summable.tsum_eq_zero_add]
    simp [g, coefficient]
  rw [hconst]
  exact h.const_add _

theorem series_continuous (k : ℕ) : Continuous (series k) :=
  continuous_iff_continuousAt.mpr (fun x => (seriesDerivative k x).continuousAt)

theorem coeff_shift (k n : ℕ) (x : ℝ) :
    coefficient (k+1) x n = coefficient k x n / (n+k+1 : ℝ) := by
  simp only [coefficient, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  rw [div_div]
  ring

theorem coeff_next (n : ℕ) (x : ℝ) :
    coefficient 0 x (n+1) = x * coefficient 0 x n / (n+1 : ℝ)^2 := by
  simp only [coefficient, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  rw [← mul_div_assoc, div_div]
  ring

theorem coeff_moment (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * coefficient k x n) (x * series (k+1) x) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((coeffSum (k+1) x).mul_left x).congr_fun (fun i => ?_)
  rw [coefficient, coefficient, Nat.factorial_succ i, pow_succ, show i+1+k = i+(k+1) by omega]
  push_cast
  field_simp

theorem series_recurrence (x : ℝ) : series 0 x = series 1 x + x * series 2 x := by
  apply (coeffSum _ _).unique
  refine ((coeffSum 1 x).add (coeff_moment 1 x)).congr_fun (fun n => ?_)
  rw [coeff_shift 0, Nat.cast_zero, add_zero]
  field_simp
  ring

theorem series_lower36 : 9000 < series 0 36 := by
  have h := (coeffSum 0 36).summable.sum_le_tsum (range 7)
    (fun n _ => coeff_nonneg 0 (show (0:ℝ) ≤ 36 by norm_num) n)
  rw [(coeffSum 0 36).tsum_eq] at h
  refine lt_of_lt_of_le ?_ h
  norm_num [sum_range_succ, coefficient, Nat.factorial]

/-- The tilted count has strictly positive variance at positive parameters. -/
theorem first_square {z : ℝ} (hz : 0 ≤ z) :
    z * series 1 z ^ 2 < series 0 z ^ 2 := by
  let A := series 0 z
  let B := series 1 z
  have head := (hasSum_nat_add_iff' 1).mpr (coeffSum 0 z)
  rw [sum_range_one, show coefficient 0 z 0 = 1 by simp [coefficient]] at head
  have h := (((coeffSum 0 z).mul_left (z*B^2)).sub
    ((coeffSum 1 z).mul_left (2*z*A*B))).add (head.mul_left (A^2))
  have hh := h.nonneg (by
    intro n
    rw [coeff_shift 0, Nat.cast_zero, add_zero, coeff_next]
    convert mul_nonneg (mul_nonneg hz (coeff_nonneg 0 hz n))
      (sq_nonneg (B - A / (n+1 : ℝ))) using 1
    field_simp
    ring)
  change 0 ≤ z*B^2*A - 2*z*A*B*B + A^2*(A-1) at hh
  have hp : 0 < A := series_pos _ hz
  change z*B^2 < A^2
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith only [hh, sq_pos_of_pos hp]

/-- The tilted count has variance at most its expectation. -/
theorem second_square {z : ℝ} (hz : 0 ≤ z) :
    series 0 z ^ 2 ≤ (series 0 z + z * series 1 z) * series 1 z := by
  let A := series 0 z
  let B := series 1 z
  have h := (((coeffSum 1 z).mul_left (A^2)).sub
    ((coeffSum 0 z).mul_left (2*A*B))).add
    (((coeffSum 0 z).add (coeff_moment 0 z)).mul_left (B^2))
  have hh := h.nonneg (by
    intro n
    rw [coeff_shift 0, Nat.cast_zero, add_zero]
    convert mul_nonneg (div_nonneg (coeff_nonneg 0 hz n) (by positivity : (0:ℝ) ≤ n+1))
      (sq_nonneg (A - (n+1 : ℝ)*B)) using 1
    field_simp
    ring)
  change 0 ≤ A^2*B - 2*A*B*A + B^2*(A+z*B) at hh
  have hp : 0 < B := series_pos _ hz
  change A^2 ≤ (A+z*B)*B
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

/-- A strict shifted coefficient inequality used in the stationary equation. -/
theorem third_square {z : ℝ} (hz : 0 < z) :
    series 1 z ^ 2 < 2 * series 0 z * series 2 z := by
  let A := series 0 z
  let B := series 1 z
  let C := series 2 z
  have hp : 0 < A := series_pos _ hz.le
  have h := (((coeffSum 0 z).mul_left (B^2)).sub
    ((coeffSum 1 z).mul_left (2*A*B))).add ((coeffSum 2 z).mul_left (2*A^2))
  have hsum : HasSum (fun n : ℕ => coefficient 0 z n *
      ((B - A / (n+1 : ℝ))^2 + A^2*n / ((n+1 : ℝ)^2 * (n+2 : ℝ))))
      (B^2*A - 2*A*B*B + 2*A^2*C) := by
    refine h.congr_fun (fun n => ?_)
    rw [coeff_shift 1, coeff_shift 0, Nat.cast_zero, add_zero, Nat.cast_one]
    field_simp
    ring
  have hh : 0 < B^2*A - 2*A*B*B + 2*A^2*C := by
    rw [← hsum.tsum_eq]
    apply hsum.summable.tsum_pos _ 1
    · have hi : coefficient 0 z 1 = z := by simp [coefficient]
      rw [hi]
      positivity
    · intro n
      exact mul_nonneg (coeff_nonneg 0 hz.le n) (by positivity)
  change B^2 < 2*A*C
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh]

theorem degreeMean_pos {z : ℝ} (hz : 0 < z) : 0 < degreeMean z :=
  div_pos (mul_pos hz (series_pos _ hz.le)) (series_pos _ hz.le)

@[simp] theorem degreeMean_zero : degreeMean 0 = 0 := by simp [degreeMean]

/-- Quadratic bounds for the tilted mean. -/
theorem degreeMeanBounds (z : ℝ) (hz : 0 < z) :
    0 < degreeMean z ∧ degreeMean z ^ 2 < z ∧ z ≤ degreeMean z * (degreeMean z + 1) := by
  have hA := series_pos 0 hz.le
  refine ⟨degreeMean_pos hz, ?_, ?_⟩
  · have hh := first_square hz.le
    unfold degreeMean
    field_simp
    linarith only [hh]
  · have hh := second_square hz.le
    unfold degreeMean
    field_simp
    linarith only [hh]

end RankTilt
