module

public import ReceiverTest.SameGraph
public import ReceiverTest.SparseEstimate
public import ReceiverTest.CellCoupling

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

lemma transfer_scores {x : Odds} {b : ℕ → ℝ} {P Q : Rows}
    (h : ∀ n, (P n).map observed = (Q n).map observed)
    (hp : scoreEstimates x b P) : scoreEstimates x b Q := by
  have h₁ (n : ℕ) (μ : Measure (Row n)) :
      μ.map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n) =
      (μ.map observed).map (fun A => (quadraticScore (x n) (b n) A - n)/Real.sqrt n) := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    simp only [Function.comp_def,observed_score]
  have h₂ (n : ℕ) (μ : Measure (Row n)) :
      (∫ ω, (columnRemainder (x n) (b n) ω.1 - n*(phi (degree x n)-1))^2 ∂μ) =
      (∫ A, (columnRemainder (x n) (b n) A - n*(phi (degree x n)-1))^2 ∂μ.map observed) := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [observed_remainder]
  have h₃ (n : ℕ) (δ : ℝ) (μ : Measure (Row n)) :
      μ.real {ω | δ*Real.sqrt n < |receiverGain ω.1 - quadraticScore (x n) (b n) ω.1 -
        columnRemainder (x n) (b n) ω.1|} =
      (μ.map observed).real {A | δ*Real.sqrt n < |receiverGain A - quadraticScore (x n) (b n) A -
        columnRemainder (x n) (b n) A|} := by
    rw [map_real]
    congr 1
    ext
    simp [observed_gain,observed_score,observed_remainder]
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨C,hC,he⟩ := hp.1 t
    refine ⟨C,hC,he.mono fun n hn hs => ?_⟩
    rw [h₁ n (Q n),← h n,← h₁ n (P n)]
    exact hn hs
  · obtain ⟨C,hC,he⟩ := hp.2.1
    refine ⟨C,hC,he.mono fun n hn hs => ?_⟩
    rw [h₂ n (Q n),← h n,← h₂ n (P n)]
    exact hn hs
  · intro δ hδ ε hε
    refine (hp.2.2 δ hδ ε hε).mono fun n hn hs => ?_
    rw [h₃ n δ (Q n),← h n,← h₃ n δ (P n)]
    exact hn hs

lemma recouple {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P) :
    ∃ Q : Rows, (∀ n, IsProbabilityMeasure (Q n)) ∧ coupled x b Q ∧
      (∀ n, (P n).map observed = (Q n).map observed) ∧
      scoreEstimates x b Q ∧ couplingEstimate x Q := by
  obtain ⟨R,hi,hr⟩ := poissonCoupling x b hc
  have hm (n) : IsProbabilityMeasure (aggregate R n) := map_probability (R n) _
  have hg : graphNull x b (aggregate R) := fun n => ⟨(hr.1 n).1,(hr.1 n).2.1⟩
  have he := same_graph hl hg
  exact ⟨aggregate R,hm,hr.1,he,transfer_scores he hq,sparseEstimate x b R hc hr⟩

end Matching

end ReceiverTest
