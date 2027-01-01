module

public import CliqueSubdivisions.ArmsLimits

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem arm_bound (D k n : ℕ) (hD : 4 ≤ D) (hk : 65536*(D+1)^4 ≤ k)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (fun S => routeEligible D k S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)) ≤
      16777216 * ((D:ℝ)+1)^6 / k := by
  refine (Arms.finite_routing hD hk w hw hw₁ hc).trans ?_
  rw [Arms.risk, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

theorem positive_routing (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D) : PositiveRouting D := by
  exact Arms.positive hD hp

theorem fixed_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact fixed_threshold D hD hp (positive_routing D hD hp) m

theorem independent_clique_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact independent_threshold D hD hp (positive_routing D hD hp) p hprob

end

end CliqueSubdivisions
