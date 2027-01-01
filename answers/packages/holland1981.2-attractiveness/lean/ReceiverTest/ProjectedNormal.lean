module

public import ReceiverTest.ProjectedThird
public import ReceiverTest.ProjectedChar

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

lemma normal_limit (m : ℕ → ℕ) (d v A s : ℕ → ℝ)
    (X : ℕ → ℕ → ℝ) (Y : (i : ℕ) → (Fin (m i) → ℕ) → ℝ)
    (hY : ∀ i w, Y i w = ∑ j, X i (w j))
    (hm : Tendsto m atTop atTop) (hg : Tendsto (fun i => (m i:ℝ)*A i) atTop atTop)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ i in atTop, 0 < d i ∧ 0 < A i ∧ 0 < s i ∧ c*A i*s i^2 ≤ v i ∧
      HasSum (fun k => prob (d i) k * X i k) 0 ∧
      HasSum (fun k => prob (d i) k * (X i k)^2) (v i) ∧
      ∃ b ≤ C*A i*s i^3, HasSum (fun k => prob (d i) k * |X i k|^3) b) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {w | Y i w ≤ Real.sqrt (m i) * Real.sqrt (v i) * t})
      normalCDF) atTop (𝓝 0) := by
  have hm' : Tendsto (fun i => (m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hs : ∀ᶠ i in atTop, 0 < Real.sqrt (m i) * Real.sqrt (v i) := by
    filter_upwards [hm'.eventually (eventually_gt_atTop 0),h] with i hi hh
    obtain ⟨_,ha,hs,hv,_⟩ := hh
    have hv' : 0 < v i := lt_of_lt_of_le (by positivity) hv
    positivity
  have hchar (t : ℝ) :
      Tendsto (fun i => charFun ((poissonRow (m i) (d i)).map
        (fun w => (Y i w - 0)/(Real.sqrt (m i) * Real.sqrt (v i)))) t)
        atTop (𝓝 (Complex.exp (-(1:ℂ)*(t:ℂ)^2/2))) := by
    refine ((Complex.tendsto_one_add_div_pow_exp (-(1:ℂ)*(t:ℂ)^2/2)).comp hm).congr_dist ?_
    have ht := (Real.tendsto_sqrt_atTop.comp hg).const_div_atTop
      (4*|t|^3*C/(Real.sqrt c)^3)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [h,hm'.eventually (eventually_gt_atTop 0),
      hm'.eventually (eventually_ge_atTop (t^2/2))] with i hh hi hti
    obtain ⟨hd,ha,hs,hv,h₁,h₂,h₃⟩ := hh
    rw [dist_comm,dist_eq_norm]
    simp only [hY,sub_zero]
    exact product_error (m i) hi t (by linarith) (X i) (d i) (v i) c C (A i) (s i)
      hd hc hC ha hs hv h₁ h₂ h₃
  have h' := normal_cdf_of_char (fun i => poissonRow (m i) (d i)) Y (fun _ => 0)
    (fun i => Real.sqrt (m i) * Real.sqrt (v i)) 1 (fun _ => measurable_of_countable _)
    (fun _ => by positivity) hs one_pos (by simpa only [Complex.ofReal_one] using hchar)
  simpa only [zero_add,Real.sqrt_one,div_one] using h'

lemma residual_mean (d : ℝ) (hd : 0 < d) :
    HasSum (fun k => prob d k * (D d k - phi d - deriv phi d*((k:ℝ)-d))) 0 := by
  have h := (devianceMeanSum d hd).sub ((centered_count d hd).mul_right (deriv phi d))
  rw [zero_mul,sub_zero] at h
  exact h.congr_fun fun k => by ring

private lemma lower_bound (d : ℕ → ℝ) (hd : ∀ᶠ i in atTop, 0 < d i)
    (a : ℝ) (ha : 0 ≤ a) (hlim : Tendsto d atTop (𝓝 a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c*(d i)^2 ≤ projectedVariance (d i) := by
  have h : ∃ r : ℝ, 0 < r ∧
      Tendsto (fun i => projectedVariance (d i) / (d i)^2) atTop (𝓝 r) := by
    rcases ha.eq_or_lt with ha|ha
    · subst a
      have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
      exact ⟨_,by positivity,projected_small.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hd⟩)⟩
    have h₁ := projected_cont.continuousAt (Ioi_mem_nhds ha)
    exact ⟨_,div_pos (residual_pos a ha) (by positivity),
      (h₁.tendsto.comp hlim).div (hlim.pow 2) (by positivity)⟩
  obtain ⟨r,hr,ht⟩ := h
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [hd,ht.eventually (le_mem_nhds (show r/2 < r by linarith))] with i hi he
  exact (le_div_iff₀ (by positivity : 0 < (d i)^2)).mp he

end Projection

/-- The centered Poisson sum for a vanishing mean. See `thm:poissonlimits`. -/
theorem poissonKnownNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hlim : Tendsto d atTop (𝓝 0))
    (hg : Tendsto (fun i => (m i:ℝ)*d i) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y - m i * phi (d i) ≤
        Real.sqrt (m i) * Real.sqrt (devianceVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := Projection.known_third
  have h₀ : Tendsto d atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hlim,hd⟩
  have h₁ := Projection.known_small.comp h₀
  have h₂ := Real.tendsto_log_nhdsGT_zero.comp h₀
  refine Projection.normal_limit m d (fun i => devianceVariance (d i)) d (fun i => |Real.log (d i)|)
    (fun i k => D (d i) k - phi (d i)) (fun i Y => poissonSum (d i) Y - m i*phi (d i))
    (fun i Y => by simp [poissonSum,sum_sub_distrib]) hm hg 1 C one_pos hC ?_
  filter_upwards [hd,hlim.eventually (ge_mem_nhds one_pos),h₂.eventually (eventually_le_atBot (-1)),
    h₁.eventually (le_mem_nhds (by norm_num : (1:ℝ) < 4))] with i hi hu hl hv
  change Real.log (d i) ≤ -1 at hl
  have hlog : Real.log (d i) ≠ 0 := by linarith
  refine ⟨hi,hi,abs_pos.mpr hlog,?_,devianceMeanSum _ hi,(devianceSquareSum _ hi).1,
    h _ hi hu hl⟩
  rw [sq_abs,mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < d i * (Real.log (d i))^2)).mp hv

/-- The residual Poisson sum for a bounded mean. See `thm:poissonlimits`. -/
theorem poissonProjectedNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (a : ℝ) (ha : 0 ≤ a) (hlim : Tendsto d atTop (𝓝 a))
    (hg : Tendsto (fun i => (m i:ℝ)*d i^2) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonResidual (d i) Y ≤
        Real.sqrt (m i) * Real.sqrt (projectedVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := Projection.projected_third (a+1) (by linarith)
  obtain ⟨c,hc,hv⟩ := Projection.lower_bound d hd a ha hlim
  refine Projection.normal_limit m d (fun i => projectedVariance (d i)) (fun i => d i^2)
    (fun _ => 1)
    (fun i k => D (d i) k - phi (d i) - deriv phi (d i)*((k:ℝ)-d i))
    (fun i Y => poissonResidual (d i) Y) ?_ hm hg c C hc hC ?_
  · intro i Y
    simp [poissonResidual,poissonSum,sum_sub_distrib,← mul_sum]
  filter_upwards [hd,hv,hlim.eventually (ge_mem_nhds (show a < a+1 by linarith))] with i hi hl hu
  exact ⟨hi,by positivity,one_pos,by simpa only [one_pow,mul_one] using hl,
    Projection.residual_mean _ hi,Projection.residual_square _ hi,
    by simpa only [one_pow,mul_one] using h _ hi hu⟩

end ReceiverTest
