module

public import Entrance.NestedTrace

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {m n : ℕ} {x : Row n} {q : ℝ} {s : Row m}
    {S A : Part n} {J : Part m} {l : Fin m} {T : Fin m → Part n}

/-- At vertices outside the current set, record the graph's missing edges
and the lower bounds on both systems of clocks. -/
structure Boundary (n : ℕ) where
  D : Part n
  H : Bonds n
  u : Row n
  v : Row n

namespace Boundary

variable (B : Boundary n)

structure Valid (x : Row n) (q : ℝ) (S : Part n) : Prop where
  outside : Disjoint B.D S
  first : ∀ e ∈ B.H, e.1 ∈ B.D
  oriented : ∀ e ∈ B.H, e.swap ∉ B.H
  graph_time : ∀ i ∈ B.D, 0 ≤ B.u i
  queue_time : ∀ i ∈ B.D, 0 ≤ B.v i
  balance : (∑ i ∈ B.D, q*x i*B.v i) =
    (∑ i ∈ B.D, x i*B.u i) + q * ∑ e ∈ B.H, x e.1*x e.2

def empty (n : ℕ) : Boundary n := ⟨∅,∅,0,0⟩

lemma empty_valid (x : Row n) (q : ℝ) (S : Part n) : (empty n).Valid x q S := by
  constructor <;> simp [empty]

def restrict (x : Row n) (q r : ℝ) (S A : Part n) : Boundary n where
  D := B.D ∪ (S \ A)
  H := B.H ∪ ((S \ A) ×ˢ A)
  u := fun i => if i ∈ S \ A then r else B.u i
  v := fun i => if i ∈ S \ A then service x q r A else B.v i

def graph (G : SimpleGraph (Fin n)) (a : Row n) : Prop :=
  avoidsEdges G B.H ∧ ∀ i ∈ B.D, B.u i < a i

def queue (a : Row n) : Prop := ∀ i ∈ B.D, B.v i < a i

lemma measurable_graph (G : SimpleGraph (Fin n)) : MeasurableSet {a | B.graph G a} := by
  unfold graph
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
    (MeasurableSet.const _).imp (measurableSet_lt measurable_const (measurable_pi_apply i)))

lemma measurable_queue : MeasurableSet {a | B.queue a} := by
  unfold queue
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (MeasurableSet.const _).imp (measurableSet_lt measurable_const (measurable_pi_apply i))

variable {B : Boundary n} {ν : SimpleGraph (Fin n) → ℝ}

lemma base (hx : ∀ i, 0 < x i) (hq : 0 < q) (hν : EdgeLaw x q ν)
    (hB : B.Valid x q S) :
    (∑ G, ν G * (clocks x).real {a | B.graph G a}) =
      (clocks (fun i => q*x i)).real {a | B.queue a} := by
  have he (G : SimpleGraph (Fin n)) :
      ν G * (clocks x).real {a | B.graph G a} =
        (if avoidsEdges G B.H then ν G else 0) * Real.exp (-(∑ i ∈ B.D, x i*B.u i)) := by
    by_cases hg : avoidsEdges G B.H
    · simp only [graph,hg,true_and,ite_true]
      rw [joint_survival hx _ _ hB.graph_time]
    simp [graph,hg]
  simp only [he,queue]
  rw [← sum_mul,hν.2 _ hB.oriented,joint_survival (fun i => mul_pos hq (hx i)) _ _ hB.queue_time,
    hB.balance,neg_add,Real.exp_add,mul_comm]

lemma split_weight {D E : Part n} (h : Disjoint D E) (z w : Row n) (r : ℝ) :
    (∑ i ∈ D ∪ E, z i * (if i ∈ E then r else w i)) =
      (∑ i ∈ D, z i*w i) + (∑ i ∈ E, z i)*r := by
  rw [sum_union h,sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.disjoint_left.mp h hi)]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]

lemma restrict_valid (hx : ∀ i, 0 < x i) (hq : 0 < q) {r : ℝ} (hr : 0 < r)
    (hB : B.Valid x q S) (hA : A ⊆ S) : (B.restrict x q r S A).Valid x q A := by
  have hD : Disjoint B.D (S \ A) := hB.outside.mono_right sdiff_subset
  have hH : Disjoint B.H ((S \ A) ×ˢ A) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    exact Finset.disjoint_left.mp hD (hB.first e he) (mem_product.mp he').1
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hia
    rcases mem_union.mp hi with hid|his
    · exact Finset.disjoint_left.mp hB.outside hid (hA hia)
    exact (mem_sdiff.mp his).2 hia
  · intro e he
    rcases mem_union.mp he with he|he
    · exact mem_union_left _ (hB.first e he)
    exact mem_union_right _ (mem_product.mp he).1
  · intro e he he'
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp he' with he'|he'
    · exact hB.oriented e he he'
    · exact Finset.disjoint_left.mp hB.outside (hB.first e he) (hA (mem_product.mp he').2)
    · exact Finset.disjoint_left.mp hB.outside (hB.first _ he') (hA (mem_product.mp he).2)
    exact (mem_sdiff.mp (mem_product.mp he).1).2 (mem_product.mp he').2
  · intro i hi
    simp only [restrict]
    split
    · exact hr.le
    next h => exact hB.graph_time i ((mem_union.mp hi).resolve_right h)
  · intro i hi
    simp only [restrict]
    split
    · exact service_nonneg (fun i => (hx i).le) hq hr _
    next h => exact hB.queue_time i ((mem_union.mp hi).resolve_right h)
  · simp only [restrict]
    rw [split_weight hD (fun i => q*x i),split_weight hD x,sum_union hH,hB.balance,
      sum_product,← sum_mul_sum,service,← mul_sum,← mul_sum]
    field_simp
    ring

lemma split_times {D E : Part n} (h : Disjoint D E) (a w : Row n) (r : ℝ) :
    (∀ i ∈ D ∪ E, (if i ∈ E then r else w i) < a i) ↔
      (∀ i ∈ D, w i < a i) ∧ (∀ i ∈ E, r < a i) := by
  rw [Finset.forall_mem_union]
  exact and_congr
    ⟨fun hf i hi => by simpa only [ite_eq_right (Finset.disjoint_left.mp h hi)] using hf i hi,
      fun hf i hi => by rw [ite_eq_right (Finset.disjoint_left.mp h hi)]; exact hf i hi⟩
    ⟨fun hf i hi => by simpa only [ite_eq_left hi] using hf i hi,
      fun hf i hi => by rw [ite_eq_left hi]; exact hf i hi⟩

lemma restrict_graph (hB : B.Valid x q S) (r : ℝ) (A : Part n) (G : SimpleGraph (Fin n))
    (a : Row n) :
    B.graph G a ∧ closed (grow G (marked a r)) S A ↔
      (B.restrict x q r S A).graph G a := by
  have hD : Disjoint B.D (S \ A) := hB.outside.mono_right sdiff_subset
  rw [grow_closed]
  simp only [graph,restrict,split_times hD]
  simp only [avoidsEdges,Finset.forall_mem_union,marked,mem_filter,
    mem_univ,true_and,not_le]
  tauto

lemma restrict_queue (hB : B.Valid x q S) (r : ℝ) (A : Part n) (a : Row n) :
    B.queue a ∧ closed (discover x q r a) S A ↔
      (B.restrict x q r S A).queue a := by
  rw [discover_closed]
  exact (split_times (hB.outside.mono_right (show S \ A ⊆ S from sdiff_subset))
    a B.v (service x q r A)).symm

end Boundary

end

end Entrance.Forward.Nested
