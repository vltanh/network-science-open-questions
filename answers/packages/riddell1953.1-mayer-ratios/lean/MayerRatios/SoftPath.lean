module

public import MayerRatios.SoftCrossing
public import MayerRatios.EveryShift

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

lemma track_identity {L R : ℝ} {A F : ℂ → ℂ} (hx : start L ∈ Set.Ioo 0 R)
    (h : RealInverse f A R) (ha : AnalyticOnNhd ℂ A (track L))
    (hm : Set.MapsTo A (track L) (strip R)) (hf : AnalyticOnNhd ℂ F (strip R))
    (he : ∀ x ∈ Set.Ioo (0:ℝ) R, F x = (pressure f x : ℂ)) :
    Set.EqOn (F ∘ A) id (track L) := by
  have hc : AnalyticOnNhd ℂ (F ∘ A) (track L) :=
    fun w hw => (hf _ (hm hw)).comp (ha w hw)
  have hz := start_mem L
  refine hc.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id)
    (connected L) hz (Glue.real_agreement (hc _ hz) analyticAt_id ?_)
  have ht := (ha _ hz).continuousAt.comp (Complex.continuous_ofReal.continuousAt (x := start L))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,
    ht.eventually ((open_strip R).eventually_mem (hm hz))] with y hy hy'
  exact h.anchor he (Set.Ioo_subset_Icc_self hy) hy'

/-- A holomorphic upper continuation cannot have the pressure germ of a law close
to a sufficiently narrow gap. -/
theorem blocked :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ ‖z‖ < r} ∧
        ∀ᶠ x : ℝ in 𝓝[>] 0, F x = (physicalPressure f (Real.log x) : ℂ) := by
  apply whole_interval
  filter_upwards [eventually_gt_atTop (2:ℝ),arc_signs tilt expansion] with L hL hs
  obtain ⟨R,hR,hx,δ,hδ,h⟩ := crossing_data hL hs.1 hs.2.1 hs.2.2
  refine ⟨δ,hδ,?_⟩
  rintro f hf hc ⟨r,hr,P,hP,hP'⟩
  obtain ⟨A,hi,ha,hm,hu,hd⟩ := h f hf hc
  obtain ⟨F,hF,he⟩ := glueThrough isPreconnected_Ioo
    (Ioo_mem_nhdsGT (zero_lt_one.trans_le hR)) hi.germ hr hP hP'
  obtain ⟨s,h₁,h₂,h₃⟩ := meets_real ha hu hd
  have h₄ : F (A s) = s := track_identity hx hi ha hm hF he h₁
  have hz : (A s).re ∈ Set.Ioo (0:ℝ) R := (hm h₁).resolve_left (by simp [h₃])
  have h₅ := congrArg Complex.im h₄
  rw [show A s = ((A s).re:ℂ) from Complex.ext rfl h₃,he _ hz,Complex.ofReal_im] at h₅
  exact h₂.ne h₅

end
end MayerRatios.Soft
