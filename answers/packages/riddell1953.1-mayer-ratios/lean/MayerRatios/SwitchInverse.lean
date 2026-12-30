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

def post (x v : ℝ) := (x:ℂ) + v*Complex.I

lemma continuous_post (x : ℝ) : Continuous (post x) := by unfold post; fun_prop

@[simp] lemma post_im (x v : ℝ) : (post x v).im = v := by simp [post]

@[simp] lemma post_re (x v : ℝ) : (post x v).re = x := by simp [post]

@[simp] lemma post_zero (x : ℝ) : post x 0 = x := by simp [post]

lemma upperOpen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

lemma upper_cut (r : ℝ) : upper ⊆ cut r := fun _ hz => Or.inl (ne_of_gt hz)

end
end MayerRatios.Switch
