module

public import LastCycles.BinCost
public import LastCycles.BinGeometry
public import LastCycles.BinSum
public import LastCycles.Conditional
public import LastCycles.Contacts
public import LastCycles.Defs
public import LastCycles.EdgeCost
public import LastCycles.EdgeStep
public import LastCycles.Envelope
public import LastCycles.Interpolation
public import LastCycles.LateFirst
public import LastCycles.PackingCount
public import LastCycles.Packs
public import LastCycles.PoissonPrice
public import LastCycles.Potential
public import LastCycles.Prefix
public import LastCycles.Presence
public import LastCycles.Products
public import LastCycles.RecordSum
public import LastCycles.Records
public import LastCycles.Roots
public import LastCycles.SpanBound
public import LastCycles.StoppingLevel
public import LastCycles.Thaw
public import LastCycles.Trace
public import LastCycles.TraceLaws
public import LastCycles.VertexCost
public import LastCycles.VertexStep
public import LastCycles.Violation

@[expose] public section
open Finset
open LateClique LastCycles
open scoped Classical
noncomputable section

namespace LastCyclesChallenge

theorem boundedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, finalMoment d l r n ≤ C := by
  exact LastCycles.boundedMoments d l r hd hl

theorem lateMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤ C / (1+(S:ℝ))^(l-1) := by
  exact LastCycles.lateMean d l hd hl

theorem lateMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
      |finalMoment d l r n - earlyMoment d l r n S| ≤ ε := by
  exact LastCycles.lateMoments d l r hd hl

theorem conditionedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    Filter.Tendsto (fun n => regularMoment d l r n - finalMoment d l r n)
      (evenOrders d) (nhds 0) := by
  exact LastCycles.conditionedMoments d l r hd hl

end LastCyclesChallenge
