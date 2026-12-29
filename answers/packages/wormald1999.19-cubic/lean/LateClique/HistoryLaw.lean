module

public import LateClique.HistoryDefs
public import LateClique.ScheduleTests
public import LateClique.RankAsymptotic
public import LateClique.HistoryLimit
public import LateClique.HistoryShape

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

/-- The expected first insertion rank diverges under the same conditioning. See `cor:mean`. -/
theorem meanRank {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    Filter.Tendsto (fun m : ℕ =>
      markedMean (m:=m) d E (fun σ _ => firstRank σ) /
        process (V := Fin k ⊕ Fin m) d (realizes d E))
      (evenOrders d) Filter.atTop := by
  exact mean_rank_limit hk hd he

/-- Conditional on disconnection and regularity, a uniform clique location,
an independent schedule and an ordinary exterior run reproduce the entire
accepted edge history in total variation. The order is m + (d + 1). See `main:reconstruct`. -/
theorem disconnectedHistoryLaw (d : ℕ) (hd : 3 ≤ d) :
    (∀ᶠ m in evenOrders d, 0 < joint (m+(d+1)) d) ∧
    ∀ f : ∀ m, EdgeHistory (Fin (m+(d+1))) → ℝ,
      (∀ m w, 0 ≤ f m w ∧ f m w ≤ 1) →
      Filter.Tendsto (fun m : ℕ =>
        disconnectedHistory (m+(d+1)) d (f m) -
          independentMean d (fullSet (d+1)) (uniformSites (d+1) m (f m)))
        (evenOrders d) (nhds 0) := by
  exact ⟨disconnected_mass_pos hd,disconnected_history_limit hd⟩

end LateClique
