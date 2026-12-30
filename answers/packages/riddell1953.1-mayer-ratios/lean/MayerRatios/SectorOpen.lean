module

public import MayerRatios.SectorOpenKernel

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

private lemma tilt_continuous {μ : Laws} {X : ℝ} (hx : kernel (law μ) X ≠ 0) (w : ℂ) :
    ContinuousAt (fun p : Laws × ℂ => tilt (law p.1) X p.2) (μ,w) := by
  have hn : Continuous (fun p : Laws × ℂ => kernel (law p.1) (X+p.2)) :=
    continuous_kernel.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hd : Continuous (fun p : Laws × ℂ => kernel (law p.1) X) :=
    continuous_kernel.comp (continuous_fst.prodMk continuous_const)
  exact hn.continuousAt.div hd.continuousAt hx

private lemma avoid {μ : Laws} {X r : ℝ} (hX : 0 < X) (hx : kernel (law μ) X ≠ 0)
    {ξ : Laws → ℂ} (hξ : ContinuousAt ξ μ)
    (h : ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 2*r → 1 + w / X ≠ ξ μ * tilt (law μ) X w) :
    ∀ᶠ ν in 𝓝 μ, ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 2*r →
      1 + w / X ≠ ξ ν * tilt (law ν) X w := by
  let K := {w : ℂ | 0 ≤ w.re} ∩ Metric.closedBall 0 (2*r)
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re)
  have hu : ∀ᶠ ν in 𝓝 μ, ∀ w ∈ K, 1 + w / X ≠ ξ ν * tilt (law ν) X w := by
    refine hk.eventually_forall_of_forall_eventually
      (P := fun ν w => 1 + w / X ≠ ξ ν * tilt (law ν) X w) ?_
    intro w hw
    have hd : ContinuousAt (fun p : Laws × ℂ => 1 + p.2 / X) (μ,w) :=
      continuousAt_const.add (continuousAt_snd.div continuousAt_const
        (Complex.ofReal_ne_zero.mpr hX.ne'))
    have he : ContinuousAt (fun p : Laws × ℂ => ξ p.1 * tilt (law p.1) X p.2) (μ,w) :=
      (hξ.comp continuousAt_fst).mul (tilt_continuous hx w)
    have hn := h w hw.1 (by simpa using hw.2)
    exact (hd.sub he).eventually_ne (sub_ne_zero.mpr hn) |>.mono
      (fun _ hn' => sub_ne_zero.mp hn')
  exact hu.mono fun _ hv w hw hr => hv w ⟨hw,by simpa using hr⟩

/-- The certificate persists in an open neighbourhood in the weak topology. -/
theorem testOpen {ε M : ℝ} (hm : 0 < M) :
    IsOpen {μ : Laws | Test (law μ) ε M} := by
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  obtain ⟨X,v,r,hX,hr,hr',he,hv,hξ,havoid⟩ := hμ
  have hx : kernel (law μ) X ≠ 0 := by
    intro hz
    exact hv (by simp [tilt,hz])
  have ht : ContinuousAt (fun ν : Laws => tilt (law ν) X (axis v)) μ :=
    (tilt_continuous hx (axis v)).comp (f := fun ν : Laws => (ν,axis v))
      (by fun_prop)
  let ξ := fun ν : Laws => (1 + axis v / X) / tilt (law ν) X (axis v)
  have hc : ContinuousAt ξ μ := continuousAt_const.div ht hv
  have hs : ∀ᶠ ν in 𝓝 μ, ‖ξ ν - 1‖ < r :=
    (hc.sub continuousAt_const).norm.tendsto.eventually (gt_mem_nhds hξ)
  have ha := avoid (by linarith only [hX,hm]) hx hc havoid
  filter_upwards [ht.eventually_ne hv,hs,ha] with ν hv' hs' ha'
  exact ⟨X,v,r,hX,hr,hr',he,hv',hs',ha'⟩

end
end MayerRatios.Sector
