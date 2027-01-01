module

public import CliqueSubdivisions.ForestFit

/-! Concentration of the full core profile and marginal limits for
clique subdivisions of fixed order. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem core_concentration (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop) :
    TightProfiles (fun n => independent (ζ n / ((n:ℝ)*(1-Real.exp (-ζ n))+ζ n))) ζ := by
  exact Forest.concentration hζ hz hg

theorem unconditional_profiles (D : ℕ) (hD : 4 ≤ D) : PositiveProfiles D := by
  exact Forest.profiles hD

theorem fixed_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact fixed_clique_threshold D hD (unconditional_profiles D hD) m

theorem independent_clique_limit (D : ℕ) (hD : 4 ≤ D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact independent_clique_threshold D hD (unconditional_profiles D hD) p hprob

end

end CliqueSubdivisions
