module

public import MayerRatios.SmoothFailure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi

/-- A shifted negative square for the gas with a gap of width one. -/
theorem shiftedFailure :
    ∃ c : Fin 21 → ℝ, hankel (fun n => moment (shell 4) (n+1)) 21 c < 0 := by
  obtain ⟨hf,hP⟩ := shellPressure 4 (by norm_num)
  obtain ⟨D,h₀,hD,hu⟩ := gap_derivatives 4 hf hP
  exact ⟨_,Witness.signed Witness.shifted 21 1 (by decide) Witness.shifted_negative _
    (Witness.certify _ D h₀ hD hu)⟩

/-- Smooth finite potentials can have a shifted negative square. -/
theorem smoothShifted :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ ∃ c : Fin 21 → ℝ, hankel (fun n => moment f (n+1)) 21 c < 0 := by
  obtain ⟨V,hV,hm⟩ := shell_approximation 4 (by norm_num)
  let g := fun i x => 1 - Real.exp (-V i x)
  have h₁ : ∀ i, Repulsive (g i) := fun i => (hV i).2.2.2.2.1
  have h₂ : ∀ i, g i ≤ shell 4 := fun i => (hV i).2.2.2.2.2
  have ht : Tendsto (fun i n => moment (g i) (n+1)) atTop
      (𝓝 (fun n => moment (shell 4) (n+1))) :=
    tendsto_pi_nhds.mpr fun n => ordered_moment_limit (by decide) (gas_shell _) h₁ h₂ hm (n+1)
  obtain ⟨c,hc⟩ := shiftedFailure
  have hn := (continuous_hankel (u := id) continuous_apply
    (continuous_const (y := c))).continuousAt.tendsto.comp ht
  obtain ⟨j,hj⟩ := (hn.eventually (gt_mem_nhds hc)).exists
  exact ⟨V j,(hV j).1,(hV j).2.1,(hV j).2.2.1,(hV j).2.2.2.1,h₁ j,c,hj⟩

end
end MayerRatios
