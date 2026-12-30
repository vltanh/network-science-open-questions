module

public import MayerRatios.GapIntegral
public import MayerRatios.GapSandwich
public import MayerRatios.GapCertified
public import MayerRatios.GapContinuity
public import MayerRatios.GapStrict

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi

/-- The exact pressure equation for a core of length three and an excluded shell. -/
theorem shellPressure (b : ℝ) (hb : b ∈ Set.Icc (3:ℝ) 6) :
    Repulsive (shell b) ∧ ∀ t : ℝ, let P := physicalPressure (shell b) t
      P = Real.exp t * (Real.exp (-3*P) + Real.exp (-6*P) - Real.exp (-b*P)) := by
  refine ⟨gas_shell _,fun t => solve_gap hb t ?_⟩
  intro s hs n
  exact gap_transform b hb (gas_shell _) n s hs

/-- A translation-invariant gas with a negative Hankel direction. -/
theorem negativeSquare :
    Repulsive (shell 4) ∧ ∃ c : Fin 17 → ℝ, hankel (moment (shell 4)) 17 c < 0 := by
  obtain ⟨hf,hP⟩ := shellPressure 4 (by norm_num)
  obtain ⟨D,h₀,hD,hu⟩ := gap_derivatives 4 hf hP
  exact ⟨hf,_,Witness.negative_hankel _ (Witness.certify _ D h₀ hD hu)⟩

/-- Symmetric powers cannot represent these moments, even in a real pre-Hilbert space. -/
theorem noSymmetricPowers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y)) (v : E) :
    ¬ ∀ n : ℕ, moment (shell 4) n = inner ℝ v ((T ^ n) v) := by
  intro h
  obtain ⟨c,hc⟩ := negativeSquare.2
  exact hc.not_ge (symmetric_nonneg T hT v h _ c)

/-- No finite initial block certifies Hankel positivity, even within this family. -/
theorem lateFailure (m : ℕ) :
    ∃ b ∈ Set.Icc (4:ℝ) 6, Repulsive (shell b) ∧
      (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment (shell b)) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment (shell b)) k c < 0 := by
  let u := fun b : ShellRange => moment (shell b)
  have hc : ∀ n, Continuous fun b => u b n :=
    continuous_shell fun b => (shellPressure b ⟨le_trans (by norm_num : (3:ℝ) ≤ 4) b.property.1,b.property.2⟩).2
  have hp : ∃ b, allSquares (u b) :=
    ⟨⟨6,by norm_num⟩,endpoint_pos⟩
  have hn : ∃ b, ¬ allSquares (u b) := by
    obtain ⟨c,hc'⟩ := negativeSquare.2
    exact ⟨⟨4,by norm_num⟩,fun h => hc'.not_ge (h 17 c)⟩
  have hs : ∀ b, allSquares (u b) → ∀ k, good (u b) k :=
    fun b => strictHankel (by decide) (gas_shell b)
  let _ : PreconnectedSpace ShellRange := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨b,hb,hK⟩ := delayed hc hp hn hs m
  exact ⟨b.val,b.property,gas_shell b,hb,hK⟩

end
end MayerRatios
