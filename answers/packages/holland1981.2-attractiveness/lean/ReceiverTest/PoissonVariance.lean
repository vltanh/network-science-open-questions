module

public import ReceiverTest.VarianceContinuous

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma square_error (y d : ℝ) (hy : 0 ≤ y) (hd : 0 < d) :
    |(D d y)^2 - (y-d)^4/d^2| ≤
      (3/Real.sqrt d)*((y-d)^6/d^3+(y-d)^4/d^2) := by
  obtain ⟨hl,hu,h⟩ := devianceTaylor y d hy hd
  have hq : 0 ≤ (y-d)^2/d := by positivity
  rw [show (y-d)^4/d^2 = ((y-d)^2/d)^2 by ring,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg hl hq)]
  have he : D d y + (y-d)^2/d ≤ 3*(y-d)^2/d := by
    rw [mul_div_assoc] at hu ⊢
    linarith
  refine (mul_le_mul he h (abs_nonneg _) (by positivity)).trans ?_
  rw [show ((y-d)^2/d)^2 = (y-d)^4/d^2 by ring]
  have hs := Real.sq_sqrt hd.le
  have ht := sq_nonneg ((y-d)^2*(|y-d|-Real.sqrt d))
  rw [mul_pow,sub_sq |y-d| (Real.sqrt d),sq_abs,hs] at ht
  have hp : 0 < Real.sqrt d := by positivity
  field_simp
  rw [show |y-d|^3=(y-d)^2*|y-d| by rw [pow_succ,sq_abs]]
  linarith only [ht]

private lemma square_bias (d : ℝ) (hd : 1 ≤ d) :
    |devianceVariance d+(phi d)^2 - (3+1/d)| ≤ 135/Real.sqrt d := by
  have hp := one_pos.trans_le hd
  obtain ⟨_,h₄,h₆⟩ := central_moments d hp
  have h := (devianceSquareSum d hp).2.sub (h₄.div_const (d^2))
  have hb := ((h₆.div_const (d^3)).add (h₄.div_const (d^2))).mul_left (3/Real.sqrt d)
  have estimate (k : ℕ) :
      |prob d k * D d k ^ 2 - prob d k * ((k:ℝ)-d)^4/d^2| ≤
      3/Real.sqrt d * (prob d k * ((k:ℝ)-d)^6/d^3 + prob d k * ((k:ℝ)-d)^4/d^2) := by
    rw [mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (prob_nonneg _ hp k)]
    apply le_trans (mul_le_mul_of_nonneg_left (square_error k d (Nat.cast_nonneg _) hp)
      (prob_nonneg _ hp k))
    apply le_of_eq; ring
  have up := hasSum_le (fun k => (abs_le.mp (estimate k)).2) h hb
  have lo := hasSum_le (fun k => (abs_le.mp (estimate k)).1) hb.neg h
  have cm : (3*d^2+d)/d^2 = 3 + 1/d := by field_simp
  have h₁ : 1/d ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : 1/d^2 ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < d^2)]; nlinarith
  have lim : 3/Real.sqrt d * ((15*d^3+25*d^2+d)/d^3 + (3*d^2+d)/d^2) ≤
      135/Real.sqrt d := by
    rw [cm,show (15*d^3+25*d^2+d)/d^3 = 15 + 25*(1/d)+1/d^2 by field_simp]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rw [← cm,abs_le]
  exact ⟨(neg_le_neg lim).trans lo,up.trans lim⟩

lemma variance_large : Tendsto devianceVariance atTop (𝓝 2) := by
  have h : Tendsto (fun d : ℝ => devianceVariance d+(phi d)^2 - (3+1/d)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop (1:ℝ)).mono square_bias) (Real.tendsto_sqrt_atTop.const_div_atTop 135)
  have ht := (h.add ((tendsto_id.const_div_atTop (1:ℝ)).const_add 3)).sub (phi_large.pow 2)
  convert ht using 2
  · simp
  · norm_num

/-- Poisson deviance has positive, continuous variance tending to two. See `eq:variance`. -/
theorem varianceLimits :
    (∀ d, 0 < d → 0 < devianceVariance d) ∧ ContinuousOn devianceVariance (Set.Ioi 0) ∧
      Tendsto devianceVariance atTop (𝓝 2) := by
  exact ⟨variance_pos, variance_continuous, variance_large⟩

end ReceiverTest
