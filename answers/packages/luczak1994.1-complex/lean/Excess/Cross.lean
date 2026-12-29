module

public import Excess.Peak

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



/-- The excess mixture has one crossing, one maximum and a decreasing right side. See `thm:critical`. -/
theorem critical (m : ℕ → ℝ) (T f : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (hd : Density T f)
    (hg : Tendsto (fun x => mass T x 2 / mass T x 0) atTop atTop)
    (hc : Continuous I) (hl : Tendsto I atBot (𝓝 0)) (hr : Tendsto I atTop (𝓝 1)) :
    Shape I ∧ ¬ Monotone I := by
  obtain ⟨ho,hn⟩ := overshoot m T I hm hp hg hr
  exact ⟨singlePeak I hc hl hr (transfer m T f I hm hp hd) ho.exists, hn⟩

end Excess
