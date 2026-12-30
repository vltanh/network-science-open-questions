module

public import MayerRatios.ValueSeries

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Value

open Away

variable {d : ℕ} {f : Space d → ℝ}

private lemma compare_slope {x U χ L : ℝ} (hx : 0 ≤ x) (hu : 1 ≤ U)
    (hi : (1-x*U)*χ = U - x*U*(χ-L)) (hp : L ≤ χ)
    (hb : 2*(x*U-Real.log U) ≤ x*(χ-L)) :
    χ - 2*(x*U)*χ/2 + 2/3 * (1*(x*U-Real.log U) + x*(χ-L*U/U)) - U ≤ 0 := by
  have hu₀ := zero_lt_one.trans_le hu
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx hu) (sub_nonneg.mpr hp)
  rw [mul_div_cancel_right₀ _ hu₀.ne']
  linarith only [hi,hb,h]

private lemma integrated (hd : 0 < d) (hf : Repulsive f) {x : ℝ}
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let U := stepSeries (rooted f) x
    let τ := x*U
    τ - τ^2/2 + 2/3 * (x*(τ-Real.log U)) ≤ edgePressure (rooted f) x := by
  let U := stepSeries (rooted f)
  let τ (t : ℝ) := t*U t
  let Q := edgePressure (rooted f)
  let F (t : ℝ) := τ t - τ t^2/2 + 2/3 * (t*(τ t-Real.log (U t))) - Q t
  have hm : AntitoneOn F (Set.Ico 0 (growth f)⁻¹) := by
    refine Negative.decreasing _ ?_
    intro t ht
    have hτ := density_derivative hd hf ht.1 ht.2
    have hU := (rooted_deriv hd hf ht.1 ht.2).log (rooted_has hd hf ht.1 ht.2).2.ne'
    have hq := Tonks.pressure_derivative (coeff hd hf)
      (fun _ h => (rooted_has hd hf h.1 h.2).1) ht
    refine ⟨_,?_,((hτ.sub ((hτ.pow 2).div_const 2)).add
      (((hasDerivAt_id' t).mul (hτ.sub hU)).const_mul (2/3))).sub hq⟩
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply]
    have hp := deficit hd hf ht.1 ht.2
    exact compare_slope ht.1 (density_one hd hf ht.1 ht.2)
      (mark_identity hd hf ht.1 ht.2) hp.1 hp.2
  have h₀ : F 0 = 0 := by simp [F,τ,Q,edgePressure]
  intro u y
  exact sub_nonpos.mp ((hm ⟨le_rfl,hx.trans_lt hr⟩ ⟨hx,hr⟩ hx).trans_eq h₀)

private lemma logarithm {x U : ℝ} (hx : 0 ≤ x) (hu : 0 < U) :
    x - (Real.exp 1)⁻¹ ≤ x * (x*U-Real.log U) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using (inv_pos.mpr (Real.exp_pos 1)).le
  have ht := Real.log_le_sub_one_of_pos (mul_pos h hu)
  rw [Real.log_mul h.ne' hu.ne'] at ht
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (Real.exp_pos 1) h))
  rw [Real.log_inv,Real.log_mul (Real.exp_pos _).ne' h.ne',Real.log_exp] at he
  have ha := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left ht h.le]

private lemma reach_scalar {x U r w χ L : ℝ} (hr : 0 < r) (hw : w < 1)
    (hx : r/2 ≤ x) (hu : 0 < U) (hp : L ≤ χ)
    (hi : (1-x*U)*χ = U - x*U*(χ-L))
    (hc : (2/r)/(1-w) < χ) : w ≤ x*U := by
  have h₀ : 0 < 1-w := sub_pos.mpr hw
  have hχ : 0 < χ := lt_trans (by positivity) hc
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  by_contra! h
  have hh : (1-w)*χ ≤ U :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h.le _) hχ.le).trans
      (hi.le.trans (sub_le_self _ (mul_nonneg (mul_pos hx' hu).le (sub_nonneg.mpr hp))))
  have hU : 2/r < U := ((div_lt_iff₀ h₀).mp hc).trans_le (by rwa [mul_comm])
  rw [div_lt_iff₀ hr] at hU
  linarith only [h,hw,hU,mul_le_mul_of_nonneg_right hx hu.le]

/-- Divergence of the susceptibility forces xU to reach every value in [0,1). -/
private lemma reach (hd : 0 < d) (hf : Repulsive f) {w : ℝ} (hw : w ∈ Set.Ico 0 1) :
    ∃ x ∈ Set.Ico (0:ℝ) (growth f)⁻¹, x * stepSeries (rooted f) x = w := by
  let r := (growth f)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.exp_pos _)
  have hm : Tendsto (stepSeries (marked f)) (𝓝[<] r) atTop := (markedEdge hd hf).1
  have hmem : ∀ᶠ x in 𝓝[<] r, x ∈ Set.Ico (r/2) r := Ico_mem_nhdsLT (by linarith)
  obtain ⟨y,hy,hχ⟩ := (hmem.and (hm.eventually (eventually_gt_atTop ((2/r)/(1-w))))).exists
  have hy₀ : 0 ≤ y := le_trans (by positivity) hy.1
  have hyw := reach_scalar hr hw.2 hy.1 (rooted_has hd hf hy₀ hy.2).2
    (deficit hd hf hy₀ hy.2).1 (mark_identity hd hf hy₀ hy.2) hχ
  let τ (t : ℝ) := t * stepSeries (rooted f) t
  have hc : ContinuousOn τ (Set.Icc 0 y) :=
    fun t ht => (density_derivative hd hf ht.1 (ht.2.trans_lt hy.2)).continuousAt.continuousWithinAt
  have hw' : w ∈ Set.Icc (τ 0) (τ y) := ⟨by simpa [τ] using hw.1,hyw⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hy₀ hc hw'
  exact ⟨x,⟨hx.1,hx.2.trans_lt hy.2⟩,h⟩

end Value

open Value

/-- Quantitative lower bound for the absolute pressure at the critical activity. -/
theorem pressureFloor {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    1/2 + 2/3 * (r - (Real.exp 1)⁻¹) ≤ edgePressure (rooted f) r := by
  intro r
  let F (w : ℝ) := w - w^2/2 + 2/3 * (r - (Real.exp 1)⁻¹)
  have h : F 1 ≤ edgePressure (rooted f) r := by
    have hc : Continuous F := by unfold F; fun_prop
    refine le_of_tendsto (x := 𝓝[<] (1:ℝ))
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with w hw
    obtain ⟨x,hx,he⟩ := reach hd hf hw
    have hl := logarithm hx.1 (Away.rooted_has hd hf hx.1 hx.2).2
    have hi := integrated hd hf hx.1 hx.2
    have hg := edge_gain hd hf hx.1 hx.2.le
    unfold F r
    rw [← he]
    dsimp only at hi hg
    linarith only [hl,hi,hg,hx.2]
  unfold F at h
  linarith only [h]

end
end MayerRatios
