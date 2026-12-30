module

public import MayerRatios.SwitchDefs
public import MayerRatios.BarrierCut

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

variable {κ : Fluid} {D : Set ℂ} {P : ℂ → ℂ} {z : ℂ}

/-- The continued pressure inverts activity locally at every point of its image. -/
lemma localInverse (ho : IsOpen D) (ha : AnalyticOnNhd ℂ P D)
    (he : ∀ z ∈ D, κ.H z (P z) = 0) (hz : z ∈ D) :
    ∀ᶠ s in 𝓝 (P z), κ.β s ≠ 0 ∧ activity κ s ∈ D ∧ P (activity κ s) = s := by
  have hb := H_ne (he _ hz)
  have ht : Tendsto (activity κ) (𝓝 (P z)) (𝓝 z) :=
    by simpa only [activity_eq (he _ hz)] using (analyticActivity hb).continuousAt.tendsto
  obtain ⟨f,_,hf,_⟩ := activity_branch hb (regular_branch ho ha he hz)
  filter_upwards [(κ.analytic _).continuousAt.eventually_ne hb,hf,ht.eventually (ho.eventually_mem hz),
    ((ha z hz).continuousAt.tendsto.comp ht).eventually hf] with s hs hh hu hu'
  change f (activity κ (P (activity κ s))) = P (activity κ s) at hu'
  rw [activity_eq (he _ hu),hh] at hu'
  exact ⟨hs,hu,hu'.symm⟩

lemma pair_iff (hs : B 1 p s ≠ 0) :
    pair p s t ↔ H 1 p (g p s) t = 0 := by
  rw [pair,H,sub_eq_zero,g,div_mul_eq_mul_div,eq_div_iff hs]

lemma shared (hs : H 1 p z s = 0) (ht : H 1 p z t = 0) :
    pair p s t := by
  unfold H at hs ht
  unfold pair
  linear_combination (B 1 p s)*ht - (B 1 p t)*hs

end
end MayerRatios.Switch
