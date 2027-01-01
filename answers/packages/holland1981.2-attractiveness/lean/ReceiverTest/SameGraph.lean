module

public import ReceiverTest.DirectedDraw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

variable {n : ℕ}

def edges (w : Row n) (e : Pair n) :=
  (w.1 e.val.1 e.val.2, w.1 e.val.2 e.val.1)

def decode (z : Pair n → Bool × Bool) (i j : Fin n) : Bool :=
  if h : i < j then (z ⟨(i,j),h⟩).1
  else if h : j < i then (z ⟨(j,i),h⟩).2 else false

def observed (w : Row n) : Digraph n := decode (edges w)

lemma observed_arc (w : Row n) : arc (observed w) = arc w.1 := by
  funext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [observed,arc,decode,h,edges]
  · simp [h,arc]
  · simp [observed,arc,decode,h,h.not_gt,edges]

lemma observed_gain (w : Row n) : receiverGain (observed w) = receiverGain w.1 := by
  simp only [receiverGain,fitLog,observed_arc]

lemma observed_score (x : Fin n → ℝ) (b : ℝ) (w : Row n) :
    quadraticScore x b (observed w) = quadraticScore x b w.1 := by
  simp only [quadraticScore,quadraticLog,centeredArc,observed_arc]

lemma observed_remainder (x : Fin n → ℝ) (b : ℝ) (w : Row n) :
    columnRemainder x b (observed w) = columnRemainder x b w.1 := by
  simp only [columnRemainder,centeredArc,observed_arc]

lemma dyad_singleton {x : Odds} {b : ℕ → ℝ} {P : Rows} (hl : graphNull x b P)
    (e : Pair n) (v : Bool × Bool) :
    ((P n).map (fun w => edges w e)).real {v} =
      dyadWeight (x n e.val.1) (x n e.val.2) (b n) v.1 v.2 := by
  rw [map_real,← (hl n).2 e.val.1 e.val.2 e.property.ne v.1 v.2]
  congr 1
  ext
  simp [edges,Prod.ext_iff]

lemma same_graph {x : Odds} {b : ℕ → ℝ} {P Q : Rows}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hp : graphNull x b P) (hq : graphNull x b Q) (n : ℕ) :
    (P n).map observed = (Q n).map observed := by
  have he (e : Pair n) :
      (P n).map (fun w => edges w e) = (Q n).map (fun w => edges w e) := by
    have := map_probability (P n) (fun w => edges w e)
    have := map_probability (Q n) (fun w => edges w e)
    apply Measure.ext_of_singleton
    intro v
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (dyad_singleton hp e v).trans (dyad_singleton hq e v).symm
  have hs {R : Rows} [∀ n, IsProbabilityMeasure (R n)] (hl : graphNull x b R) :
      (R n).map edges = Measure.pi fun e => (R n).map (fun w => edges w e) :=
    (hl n).1.map_fun_eq_pi_map (fun _ => (measurable_of_countable _).aemeasurable)
  have h : (P n).map edges = (Q n).map edges := by rw [hs hp, hs hq,funext he]
  change (P n).map (decode ∘ edges) = (Q n).map (decode ∘ edges)
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    ← Measure.map_map (measurable_of_countable decode) (measurable_of_countable edges), h]

variable {P Q : Measure (Row n)}

lemma same_mean (h : P.map observed = Q.map observed) :
    expectedDegree P = expectedDegree Q := by
  have hp (μ : Measure (Row n)) :
      (∫ ω, arcCount ω.1 ∂μ) = ∫ A, arcCount A ∂μ.map observed := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [arcCount,observed_arc]
  rw [expectedDegree,expectedDegree,hp P,hp Q,h]

lemma same_cdf (h : P.map observed = Q.map observed) :
    receiverCDF P = receiverCDF Q := by
  funext t
  have hp (μ : Measure (Row n)) :
      receiverCDF μ t = (μ.map observed).real {A | receiverGain A ≤ t} := by
    rw [receiverCDF,map_real]
    congr 1
    ext
    simp [observed_gain]
  rw [hp P,hp Q,h]

end Matching

end ReceiverTest
