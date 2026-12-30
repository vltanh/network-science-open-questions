module

public import MayerRatios.Nbc
public import MayerRatios.Anchor

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open ShiftRoot

/-- Hard rods give a simultaneous lower bound on the normalized coefficients. -/
theorem rodBound {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    (n+1:ℝ)^n / (2^n * n.factorial) ≤ rooted f n := by
  let i : Fin d := ⟨0, hd⟩
  apply total_bound hf i
  intro x hx _
  have h := increasingBound hf i x hx
  rw [tsum_fintype,Fintype.card_fin] at h
  exact h

/-- Dimension-free bounds on the growth rate and activity radius. -/
theorem radiusInterval {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.exp 1 / 2 ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (Real.exp 1)⁻¹ ≤ mass f * radius f ∧ mass f * radius f ≤ 2 / Real.exp 1 := by
  have hm : 0 < mass f := hf.pos
  have hp : 0 < growth f := Real.exp_pos _
  have h₁ := min_growth hd hf (rodBound hd hf)
  have h₂ := (growthBounds hd hf).2.1
  refine ⟨h₁,h₂,?_⟩
  rw [show mass f * radius f = (growth f)⁻¹ by unfold radius; field_simp]
  exact ⟨inv_anti₀ hp h₂, (inv_anti₀ (by positivity) h₁).trans_eq (inv_div _ _)⟩

/-- The exact one-dimensional exclusion coefficient and growth rate. -/
theorem hardRods {a : ℝ} (ha : 0 < a) :
    let f := fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0
    Repulsive f ∧ mass f = 2*a ∧
      (∀ n : ℕ, rooted f n = (n+1:ℝ)^n / (2^n * n.factorial)) ∧
      growth f = Real.exp 1 / 2 := by
  intro f
  obtain ⟨hf,hm⟩ := rods_law ha
  have he (n : ℕ) : rooted f n = rod n := by
    apply total_eq hf 0
    intro x hx h₀
    have h := increasingEq_of_lowerClique hf 0 x hx h₀
      (fun u v w _ => rods_clique (pinned x u) (pinned x v) (pinned x w))
    rw [tsum_fintype,Fintype.card_fin] at h
    exact h
  exact ⟨hf,hm,he,le_antisymm (rod_rate he) (radiusInterval (by decide) hf).1⟩

/-- Uniform ratio theorem for the signed connected graph integral. -/
theorem graphRatio :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (graphMayer f (n+2) / graphMayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by
  obtain ⟨K,hK,N,h⟩ := universalRatio
  refine ⟨K,hK,N,?_⟩
  intro d hd f hf
  rw [graphMayer_eq_mayer hf]
  exact h d hd f hf

end
end MayerRatios
