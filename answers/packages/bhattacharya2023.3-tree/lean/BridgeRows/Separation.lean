module

public import BridgeRows.Defs

@[expose] public section
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace
open scoped Classical
noncomputable section

namespace BridgeRows

variable {I Y : Type} [MeasurableSpace Y]
  {μ : Measure Y} {w A : I → Y → ℝ} {B : I → Lp ℝ 2 μ}
  {c g L : ℝ}

/-- The two possible row values give a gap on every disagreement. See `lem:gap`. -/
theorem gapPoint {u v a b x y c g : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (ha : g ≤ a) (hb : g ≤ b) (hg : 0 < g)
    (hx : u*a+x = c) (hy : v*b+y = c) :
    g * |u-v| ≤ |x-y| ∧ g^2 * |u-v| ≤ (x-y)^2 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [zero_mul, zero_add, one_mul] at hx hy
  · simp [sq_nonneg]
  · have hab : g ≤ x - y := by linarith
    simp only [zero_sub, abs_neg, abs_one, mul_one]
    exact ⟨hab.trans (le_abs_self _), pow_le_pow_left₀ hg.le hab 2⟩
  · have hab : g ≤ -(x - y) := by linarith
    simp only [sub_zero, abs_one, mul_one]
    exact ⟨hab.trans (neg_le_abs _), by simpa only [neg_sq] using pow_le_pow_left₀ hg.le hab 2⟩
  · simp [sq_nonneg]

/-- A uniform profile gap separates different rows in squared norm. See `lem:separation`. -/
theorem separated (h : Rows μ w A B c g L) {i j : I} (hij : i ≠ j) :
    g^3 ≤ L * ‖B i - B j‖^2 := by
  have hpoint : ∀ᵐ y ∂μ,
      g * |w i y - w j y| ≤ |B i y - B j y| ∧
      g^2 * |w i y - w j y| ≤ (B i y - B j y)^2 := by
    filter_upwards [h.binary i, h.binary j, h.lower i, h.lower j,
      h.flat i, h.flat j] with y hi hj hi' hj' hf hf'
    exact gapPoint hi hj hi' hj' h.gap hf hf'
  have sep : g ≤ L * difference μ (w i) (w j) := by
    by_contra! hl
    apply h.distinct i j hij
    filter_upwards [h.binary i, h.binary j, hpoint, h.variation i j] with y hi hj hp hv
    have hlt := lt_of_le_of_lt (hp.1.trans hv) hl
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp [hi,hj] at hlt ⊢
  have hi := ((h.integ i).sub (h.integ j)).abs.const_mul (g^2)
  have hj := (Lp.memLp (B i - B j)).integrable_sq
  have hm : g^2 * difference μ (w i) (w j) ≤ ‖B i - B j‖^2 := by
    rw [difference, ← integral_const_mul, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    simp only [Real.inner_apply, ← pow_two]
    apply integral_mono_ae hi hj
    filter_upwards [hpoint, Lp.coeFn_sub (B i) (B j)] with y hy hsub
    rw [hsub, Pi.sub_apply]
    exact hy.2
  nlinarith only [mul_le_mul_of_nonneg_left sep (sq_nonneg g),
    mul_le_mul_of_nonneg_left hm h.slope.le]

end BridgeRows
