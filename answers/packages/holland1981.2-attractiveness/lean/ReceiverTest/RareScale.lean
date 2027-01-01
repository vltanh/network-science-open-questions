module

public import ReceiverTest.RareProjection

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Rare Matching
attribute [local instance] aggregate_prob

theorem rareScale (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (a : ℝ) (_ha : 0 ≤ a)
    (hN : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    negligible (fun i => P (k i)) (fun _ => 1)
      (fun i ω => Real.sqrt (k i) * Real.sqrt (projectedVariance (sampleDegree ω.1)) -
        Real.sqrt (a * (8*(Real.log 2)^2))) := by
  obtain ⟨R,hp,hr⟩ := poissonCoupling x b hc
  have hs := sample_scale hc hr hk hN hh
  have ht := hs.sub_const (Real.sqrt (a * (8*(Real.log 2)^2)))
  rw [sub_self] at ht
  have h := negligible_of_limit (fun i => aggregate R (k i))
    (X := fun i ω => Real.sqrt (k i)*Real.sqrt (projectedVariance (sampleDegree ω.1)) -
      Real.sqrt (a * (8*(Real.log 2)^2))) ht
  intro δ hδ ε hε
  filter_upwards [h δ hδ ε hε] with i hi
  let E := {A : Digraph (k i) | δ * 1 <
    |Real.sqrt (k i)*Real.sqrt (projectedVariance (sampleDegree A)) -
      Real.sqrt (a * (8*(Real.log 2)^2))|}
  have he := congrArg (fun μ : Measure (Digraph (k i)) => μ.real E)
    (same_graph hl (graph_null hr) (k i))
  have hu (μ : Measure (Row (k i))) :
      (μ.map observed).real E = μ.real {ω | ω.1 ∈ E} := by
    rw [map_real]
    congr 1
    ext ω
    simp only [Set.mem_preimage,E,Set.mem_ofPred_eq,sampleDegree,arcCount,observed_arc]
  rw [hu,hu] at he
  exact he.trans_lt hi

end

end ReceiverTest
