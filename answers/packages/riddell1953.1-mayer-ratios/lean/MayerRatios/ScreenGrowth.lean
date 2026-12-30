module

public import MayerRatios.ScreenFar

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {x y k ε : ℝ}

lemma fast_growth (hd : 0 < d) (hf : Repulsive f)
    (hk : 0 < k) (hε : 0 < ε) (hit : ∀ b : Space d, ‖b‖ < ε → k ≤ overlap f b)
    (hy₀ : 0 ≤ y) (hy : y < (growth f)⁻¹)
    (hbig : 2 * stepSeries (rooted f) ((growth f)⁻¹/2) ≤ stepSeries (rooted f) y)
    (hM : 16 ≤ k*(growth f)⁻¹*stepSeries (rooted f) y) :
    ((ε*k*(growth f)⁻¹/16)^d * volume.real (Metric.ball (0:Space d) 1) / (4*mass f)) *
      stepSeries (rooted f) y ^ (d+2) ≤ stepSeries (plain f) y * stepSeries (rooted f) y := by
  have hg : 0 < growth f := Real.exp_pos _
  have hp : 0 < mass f := hf.pos
  have hu := (rooted_has hd hf hy₀ hy).2
  obtain ⟨x,⟨hx,hxy⟩,he⟩ := double_point hd hf hy₀ hy hbig
  have hs : Short f := escape_bound hf
  have hl := loss_ball hd hf hy₀ hy (t := ε * (k*(growth f)⁻¹*stepSeries (rooted f) y / 16))
    (by positivity) (fun b hb => double_ratio hd hf hs b (le_trans (by positivity) hx)
      hxy hy he (far_rate hd hf hk hε hit hx hxy hy he hM b hb))
  rw [show ε * (k*(growth f)⁻¹*stepSeries (rooted f) y / 16) =
      ε*k*(growth f)⁻¹/16 * stepSeries (rooted f) y by ring,mul_pow] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_add]
  linarith only [mul_le_mul_of_nonneg_right hl hu.le]

lemma power_growth (hd : 0 < d) (hf : Repulsive f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < (growth f)⁻¹ →
      ∃ a : ℝ, HasDerivAt (stepSeries (rooted f)) a x ∧
        c * (stepSeries (rooted f) x)^(d+2) ≤ a := by
  obtain ⟨k,ε,hk,hε,hit⟩ := overlap_near hf
  have hg : 0 < growth f := Real.exp_pos _
  have hp : 0 < mass f := hf.pos
  have hv : 0 < volume.real (Metric.ball (0:Space d) 1) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  let a := (ε*k*(growth f)⁻¹/16)^d * volume.real (Metric.ball (0:Space d) 1) / (4*mass f)
  let T := max (16 / (k*(growth f)⁻¹)) (2 * stepSeries (rooted f) ((growth f)⁻¹/2))
  have ha : 0 < a := by unfold a; positivity
  have hT : 0 < T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min a (T^d)⁻¹,by positivity,?_⟩
  intro x hx hr
  have hu := (rooted_has hd hf hx hr).2
  by_cases hb : T ≤ stepSeries (rooted f) x
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
    rw [div_le_iff₀ (by positivity),mul_comm (stepSeries _ _)] at h₁
    refine ⟨_,rooted_deriv hd hf hx hr,?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (fast_growth hd hf hk hε hit hx hr h₂ h₁)
  obtain ⟨_,⟨w,hw,he⟩,_⟩ := uniformEdge hd hf x hx hr
  refine ⟨w,hw,?_⟩
  rw [pow_add,←mul_assoc]
  refine le_trans (mul_le_of_le_one_left (sq_nonneg _) ?_)
    ((le_add_of_nonneg_right (by positivity)).trans he)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_left₀ hu.le (not_le.mp hb).le d

end
end MayerRatios.Away
