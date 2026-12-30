module

public import MayerRatios.MatrixFailure
public import MayerRatios.SmoothOrder
public import MayerRatios.SmoothShell

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi

/-- Arbitrarily late failure for smooth, even, compactly supported nonnegative potentials. -/
theorem smoothFailure (m : ℕ) :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment f) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment f) k c < 0 := by
  obtain ⟨b,hb,hf,h,k,hk,c,hc⟩ := lateFailure m
  obtain ⟨V,hV,hm⟩ := shell_approximation b ⟨by linarith [hb.1],hb.2⟩
  let g := fun i x => 1 - Real.exp (-V i x)
  have h₁ : ∀ i, Repulsive (g i) := fun i => (hV i).2.2.2.2.1
  have h₂ : ∀ i, g i ≤ shell b := fun i => (hV i).2.2.2.2.2
  have ht : Tendsto (fun i => moment (g i)) atTop (𝓝 (moment (shell b))) :=
    tendsto_pi_nhds.mpr (ordered_moment_limit (by decide) hf h₁ h₂ hm)
  have hh : ∀ᶠ i in atTop, good (moment (g i)) m :=
    ht.eventually ((open_good (u := id) continuous_apply m).eventually_mem h)
  have hneg := (continuous_hankel (u := id) continuous_apply
    (continuous_const (y := c))).continuousAt.tendsto.comp ht
  obtain ⟨j,hj,hjc⟩ := (hh.and (hneg.eventually (gt_mem_nhds hc))).exists
  exact ⟨V j,(hV j).1,(hV j).2.1,(hV j).2.2.1,(hV j).2.2.2.1,h₁ j,hj,k,hk,c,hjc⟩

end
end MayerRatios
