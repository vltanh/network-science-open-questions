module

public import CliqueSubdivisions.MarginalSupply
public import CliqueSubdivisions.Hit

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem positive_count_limit (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) :
    Tendsto (fun n => prob (independent (edgeProb n D t)) (hubs (n := n) D b))
      atTop (𝓝 (tail (intensity D t) b)) := by
  obtain ⟨ζ,hζ,hzeta,hlarge,hDmean,htight⟩ := hp t ht
  let w (n : ℕ) : EdgeSet n → ℝ := independent (edgeProb n D t)
  have hw (n : ℕ) : ∀ S, 0 ≤ w n S := edge_nonneg n D t
  have hw₁ (n : ℕ) : ∑ S, w n S = 1 := independent_sum _ _
  exact supply_from_histogram D b hD t ht w ζ hw hζ hzeta hDmean
    (core_histogram_limit w ζ hw hw₁ hζ hzeta hlarge htight (hs t ht))

theorem positive_clique_limit (D : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (hp : PositiveProfiles D) (hs : PositiveSimplicity D) (hr : PositiveRouting D) :
    Tendsto (fun n => prob (independent (edgeProb n D t))
      (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1)))))
      atTop (𝓝 (tail (intensity D t) (D+1))) := by
  have hc := positive_count_limit D (D+1) hD t ht hp hs
  have hl := hc.sub (hr t ht)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hc ?_ ?_
  · intro n
    refine sub_le_iff_le_add.mpr (prob_add (edge_nonneg n D t) ?_)
    intro S hS hbad
    refine ⟨hS, ?_⟩
    rintro ⟨L,⟨R⟩⟩
    exact hbad ⟨L, (clique_test _ _ _ (by omega) R).mpr hS⟩
  intro n
  apply prob_mono (edge_nonneg n D t)
  rintro S ⟨_, hS⟩
  exact clique_necessary (k := D+1) (by omega) hS

end

end CliqueSubdivisions
