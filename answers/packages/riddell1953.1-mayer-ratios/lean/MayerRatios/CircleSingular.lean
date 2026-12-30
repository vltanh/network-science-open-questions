module

public import MayerRatios.CircleSingularScale

@[expose] public section

namespace MayerRatios

open Filter Topology
noncomputable section

namespace CircleSingular

private lemma left_deriv {r : ℝ} {F G : ℝ → ℝ} (h : F =ᶠ[𝓝[<] r] G) :
    deriv F =ᶠ[𝓝[<] r] deriv G := by
  have hh : ∀ᶠ y in 𝓝 r, y < r → F y = G y := eventually_nhdsWithin_iff.mp h
  filter_upwards [hh.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hxr
  apply EventuallyEq.deriv_eq
  filter_upwards [hx,gt_mem_nhds (show x < r from hxr)] with y hy hyr
  exact hy hyr

variable {d : ℕ} {f : Space d → ℝ}

/-- A pressure germ agreeing from the left would give the marked series a finite limit. -/
lemma obstruction (hd : 0 < d) (hf : Repulsive f) {Q : ℝ → ℝ}
    (ha : AnalyticAt ℝ Q (growth f)⁻¹)
    (he : Q =ᶠ[𝓝[<] (growth f)⁻¹] edgePressure (rooted f)) : False := by
  let r := (growth f)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.exp_pos _)
  have h₁ : deriv Q =ᶠ[𝓝[<] r] stepSeries (rooted f) := by
    refine (left_deriv he).trans ?_
    filter_upwards [Ico_mem_nhdsLT hr] with x hx
    exact (Tonks.pressure_derivative (Value.coeff hd hf)
      (fun _ h => (Away.rooted_has hd hf h.1 h.2).1) hx).deriv
  let D := fun x => x * deriv Q x
  have h₂ : D =ᶠ[𝓝[<] r] (fun x => x * stepSeries (rooted f) x) := by
    filter_upwards [h₁] with x hx
    exact congrArg (x * ·) hx
  have h₃ : deriv D =ᶠ[𝓝[<] r] stepSeries (Value.marked f) := by
    refine (left_deriv h₂).trans ?_
    filter_upwards [Ico_mem_nhdsLT hr] with x hx
    exact (Value.density_derivative hd hf hx.1 hx.2).deriv
  have hD : AnalyticAt ℝ D r := analyticAt_id.mul ha.deriv
  have ht : Tendsto (deriv D) (𝓝[<] r) (𝓝 (deriv D r)) :=
    hD.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop (markedEdge hd hf).1 _ (ht.congr' h₃)

end CircleSingular

open CircleSingular

/-- No analytic germ at the negative endpoint can continue the pressure from the disc. -/
theorem pressureSingularity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ¬∃ P : ℂ → ℂ, AnalyticAt ℂ P (-(radius f : ℂ)) ∧
      ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) (radius f)] (-(radius f : ℂ)),
        P z = ∑' n, (mayer f n : ℂ) * z^n := by
  rintro ⟨P,hP,h⟩
  refine obstruction hd hf (analytic_scaled hP) ?_
  have hr : 0 < (growth f)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  filter_upwards [(approach hf).eventually h,Ico_mem_nhdsLT hr] with x hx hxr
  change -mass f * (P (ray f x)).re = edgePressure (rooted f) x
  rw [hx]
  exact series hd hf hxr.1 hxr.2

end
end MayerRatios
