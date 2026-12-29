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

/-- The schedule probabilities are positive precisely on the admissible schedules.
Their first rank has distribution function given by the finite terminal recurrence. -/
theorem scheduleLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    0 < normalizer E ∧
    Filter.Tendsto (scaled E) Filter.atTop (nhds (normalizer E)) ∧
    HasSum (scheduleProb E) 1 ∧
    (∀ σ, 0 ≤ scheduleProb E σ) ∧
    (∀ σ, 0 < scheduleProb E σ ↔ admissible E (firstRank σ) σ) ∧
    ∀ j : ℕ, HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ else 0)
      (scaled E j / normalizer E) := by
  exact ⟨normalizer_pos hk hd he,normalizer_limit hk hd he,schedule_total hk hd he,
    scheduleProb_nonneg hk hd he,scheduleProb_pos hk hd he,schedule_cdf hk (by omega) he⟩

/-- The first insertion rank has a reciprocal tail with an explicit positive constant. -/
theorem rankTail {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ S : ℝ, 0 < S ∧
      Filter.Tendsto (fun j : ℕ => rising 0 j k * ∑ p ∈ E, tailProb E (E.erase p) j)
        Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ) * (1 - scaled E j / normalizer E))
        Filter.atTop (nhds (S / (2 * normalizer E))) ∧
      Filter.Tendsto (fun r : ℕ => ∑ j ∈ range r, (1 - scaled E j / normalizer E))
        Filter.atTop Filter.atTop := by
  obtain ⟨S,hs,ht,hb⟩ := source_limit hk hd he
  exact ⟨S,hs,ht,rank_limit hk hd he hs ht hb,rank_diverges hk hd he⟩

/-- Conditional on a regular finish with the prescribed isolated graph E, the full
exterior edge history and internal schedule approach the independent model in total variation. -/
theorem historyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    (∀ᶠ m in evenOrders d, 0 < process (V := Fin k ⊕ Fin m) d (realizes d E)) ∧
    ∀ g : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ,
      (∀ m σ w, 0 ≤ g m σ w ∧ g m σ w ≤ 1) →
      Filter.Tendsto (fun m : ℕ => markedMean d E (g m) /
        process (V := Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (g m))
        (evenOrders d) (nhds 0) := by
  exact ⟨marked_eventually_pos hk hd he,history_limit hk hd he⟩

/-- The expected first insertion rank diverges under the same conditioning. -/
theorem meanRank {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    Filter.Tendsto (fun m : ℕ =>
      markedMean (m:=m) d E (fun σ _ => firstRank σ) /
        process (V := Fin k ⊕ Fin m) d (realizes d E))
      (evenOrders d) Filter.atTop := by
  exact mean_rank_limit hk hd he

/-- Conditional on disconnection and regularity, a uniform clique location,
an independent schedule and an ordinary exterior run reproduce the entire
accepted edge history in total variation. The order is m + (d + 1). -/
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
