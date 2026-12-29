module

public import LastCycles.Average
public import LastCycles.BinCost
public import LastCycles.BinGeometry
public import LastCycles.BinSum
public import LastCycles.BirthRate
public import LastCycles.Bonferroni
public import LastCycles.Bulk
public import LastCycles.Charges
public import LastCycles.Conditional
public import LastCycles.ConditionalMass
public import LastCycles.Contacts
public import LastCycles.CountDefs
public import LastCycles.Defs
public import LastCycles.Draw
public import LastCycles.Dynamics
public import LastCycles.EarlyError
public import LastCycles.EdgeCost
public import LastCycles.EdgeStep
public import LastCycles.EmbeddingLaw
public import LastCycles.Energy
public import LastCycles.Envelope
public import LastCycles.Falling
public import LastCycles.Fund
public import LastCycles.Hits
public import LastCycles.Intensities
public import LastCycles.Interpolation
public import LastCycles.LateFirst
public import LastCycles.LateMixed
public import LastCycles.LimitDefs
public import LastCycles.LinearFlow
public import LastCycles.Lists
public import LastCycles.LossRate
public import LastCycles.MassMoment
public import LastCycles.MixedLimit
public import LastCycles.ODE
public import LastCycles.Orbit
public import LastCycles.Overlap
public import LastCycles.PackingCount
public import LastCycles.Packs
public import LastCycles.PatSum
public import LastCycles.PatternLimit
public import LastCycles.PointMass
public import LastCycles.PoissonMoments
public import LastCycles.PoissonPrice
public import LastCycles.PopulationDrift
public import LastCycles.PositiveFlow
public import LastCycles.Potential
public import LastCycles.Prefix
public import LastCycles.Presence
public import LastCycles.Products
public import LastCycles.ProfileIntegral
public import LastCycles.RecordSum
public import LastCycles.Records
public import LastCycles.Roots
public import LastCycles.Rotation
public import LastCycles.RunPrefix
public import LastCycles.Sieve
public import LastCycles.Slices
public import LastCycles.SmoothWeight
public import LastCycles.SpanBound
public import LastCycles.SquareError
public import LastCycles.StoppingLevel
public import LastCycles.Thaw
public import LastCycles.TotalSize
public import LastCycles.Trace
public import LastCycles.TraceLaws
public import LastCycles.Transport
public import LastCycles.TupleCount
public import LastCycles.Uniform
public import LastCycles.UniqueFlow
public import LastCycles.Variation
public import LastCycles.VertexCost
public import LastCycles.VertexStep
public import LastCycles.Violation
public import LastCycles.WeightedTravel
public import LastCycles.Witness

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

theorem flowExists (d : ℕ) (hd : 2 ≤ d) (A : Type) [Fintype A] :
    ∃ R : Profile A, flow d R := by
  exact LastCycles.flowExists d hd A

theorem patternLimit (d : ℕ) (hd : 2 ≤ d)
    {A : Type} [Fintype A] (R : Profile A) (hR : flow d R)
    (E : Finset (A × A)) (he : oriented E) (q : A → ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ f : A ↪ Fin n,
      |(n:ℝ)^(#E) * runTo d (indicator (contains d E q f)) S (d*n/2) emptyGraph 0 -
        R E q S| ≤ ε := by
  exact LastCycles.patternLimit d hd R hR E he q S hS

theorem poissonMoments (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      (∀ L : List ℕ, (∀ l ∈ L, 3 ≤ l) →
        Filter.Tendsto (fun n => mixed d n L) Filter.atTop (nhds (L.map μ).prod) ∧
        Filter.Tendsto (fun n => mixedRegular d n L) (evenOrders d) (nhds (L.map μ).prod)) := by
  exact LastCycles.poissonMoments d hd

theorem poissonLaw (d : ℕ) (hd : 2 ≤ d) :
    ∃ μ : ℕ → ℝ,
      (∀ l : ℕ, 3 ≤ l → 0 < μ l ∧ ∀ R : Profile (Fin l), flow d R →
        Filter.Tendsto (cycleRate l R) Filter.atTop (nhds (μ l))) ∧
      ∀ (r : ℕ) (a : Fin r ↪ ℕ), (∀ i, 3 ≤ a i) → ∀ s : ℕ, ∀ ε : ℝ, 0 < ε →
        (∀ᶠ n in Filter.atTop, ∀ T, variation s T (countMass d n a) (independent μ a) ≤ ε) ∧
        (∀ᶠ n in evenOrders d, ∀ T,
          variation s T (countMassRegular d n a) (independent μ a) ≤ ε) := by
  exact LastCycles.poissonLaw d hd

end LastCyclesChallenge
