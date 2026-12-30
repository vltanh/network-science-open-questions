module

public import MayerRatios.ScreenRate
public import MayerRatios.Background

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {x : ℝ}

lemma avoid_sum (hd : 0 < d) (hf : Repulsive f) (b : Space d)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    Summable (fun n => avoid f b n * x^n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (avoid_bound hf b n).1 (pow_nonneg hx n))
    (fun n => mul_le_mul_of_nonneg_right (avoid_bound hf b n).2 (pow_nonneg hx n))
    (rooted_has hd hf hx hr).1

lemma avoid_range (hd : 0 < d) (hf : Repulsive f) (b : Space d)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    0 ≤ stepSeries (avoid f b) x ∧ stepSeries (avoid f b) x ≤ stepSeries (rooted f) x := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (avoid_bound hf b n).1 (pow_nonneg hx n)),?_⟩
  exact (avoid_sum hd hf b hx hr).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (avoid_bound hf b n).2 (pow_nonneg hx n))
    (rooted_has hd hf hx hr).1

lemma avoid_diff (hd : 0 < d) (hf : Repulsive f) (hs : Short f) (b : Space d)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    HasDerivAt (stepSeries (avoid f b))
      (stepSeries (escape f b) x * stepSeries (avoid f b) x) x :=
  series_rate hd hf (avoid_rate hf b) (avoid_bound hf b) hx hr (escape_has hd hf hs b hx hr).1

/-- Loss of rooted weight due to a second pin at displacement b. -/
def lossAt (f : Space d → ℝ) (x : ℝ) (b : Space d) :=
  stepSeries (rooted f) x - (1-f b)*stepSeries (avoid f b) x

lemma loss_nonneg (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) (b : Space d) : 0 ≤ lossAt f x b := by
  obtain ⟨h,h'⟩ := avoid_range hd hf b hx hr
  exact sub_nonneg.mpr ((mul_le_of_le_one_left h (sub_le_self _ (hf.nonneg _))).trans h')

lemma loss_integral (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    Integrable (lossAt f x) volume ∧
      ∫ b, lossAt f x b = mass f * stepSeries (plain f) x := by
  let F (n : ℕ) (b : Space d) := (rooted f n - (1-f b)*avoid f b n) * x^n
  have hf' (n b) : 0 ≤ F n b := by
    obtain ⟨h,h'⟩ := avoid_bound hf b n
    exact mul_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left h
      (sub_le_self _ (hf.nonneg _))).trans h')) (pow_nonneg hx n)
  have hi (n) : Integrable (F n) volume := (plain_integral hf n).1.mul_const _
  have he (n) : (∫ b, F n b) = mass f * (plain f n * x^n) := by
    simp only [F,integral_mul_const,(plain_integral hf n).2,mul_assoc]
  have hm := (lower_plain hd hf hx hr).1.mul_left (mass f)
  have hs : Summable (fun n => ∫ b, ‖F n b‖) := by
    simp_rw [Real.norm_of_nonneg (hf' _ _),he]
    exact hm
  have eq (b) : (∑' n, F n b) = lossAt f x b := by
    simp only [F, sub_mul (rooted f _) _ _, mul_assoc,lossAt,stepSeries]
    rw [((rooted_has hd hf hx hr).1).tsum_sub
      ((avoid_sum hd hf b hx hr).mul_left _),tsum_mul_left]
  have ht := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he,eq,tsum_mul_left] at ht
  refine ⟨?_,ht.symm⟩
  by_contra hn
  rw [integral_undef hn] at ht
  have hp : 0 < mass f := hf.pos
  have hz : (∫ b, F 0 b) = mass f := by
    have hu := (initialGrowth hd hf).1
    have heq : F 0 = f := by
      funext b
      simp [F,hu,avoid_start hf b]
    rw [heq]; rfl
  have hpos : 0 < mass f * (plain f 0 * x^0) := by rw [←he,hz]; exact hp
  rw [←tsum_mul_left] at ht
  exact (hm.tsum_pos (fun n => by rw [←he]; exact integral_nonneg (hf' _)) 0 hpos).ne' ht

lemma loss_ball (hd : 0 < d) (hf : Repulsive f)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) {t : ℝ} (ht : 0 < t)
    (cut : ∀ b : Space d, ‖b‖ ≤ t → stepSeries (avoid f b) x ≤ 3/4 * stepSeries (rooted f) x) :
    t^d * volume.real (Metric.ball (0:Space d) 1) * (stepSeries (rooted f) x / 4) ≤
      mass f * stepSeries (plain f) x := by
  obtain ⟨hi,he⟩ := loss_integral hd hf hx hr
  rw [←he]
  let s := Metric.closedBall (0:Space d) t
  have hv : volume.real s = t^d * volume.real (Metric.ball (0:Space d) 1) := by
    rw [Measure.addHaar_real_closedBall _ _ ht.le]
    simp [Space]
  rw [←hv,←smul_eq_mul,←setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    hi.integrableOn Metric.isClosed_closedBall.measurableSet ?_)
    (setIntegral_le_integral hi (Eventually.of_forall (loss_nonneg hd hf hx hr)))
  intro b hb
  have hh := (mul_le_of_le_one_left (avoid_range hd hf b hx hr).1
    (sub_le_self (1:ℝ) (hf.nonneg b))).trans (cut b (by simpa [s] using hb))
  unfold lossAt
  linarith only [hh]

end
end MayerRatios.Away
