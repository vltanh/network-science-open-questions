module

public import Entrance.NestedBoundary

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {m n : ℕ} {x : Row n} {q : ℝ} {s : Row m}
    {S A : Part n} {J : Part m} {l : Fin m} {T : Fin m → Part n}
    {B : Boundary n} {ν : SimpleGraph (Fin n) → ℝ}

def graphMass (x : Row n) (ν : SimpleGraph (Fin n) → ℝ) (s : Row m)
    (S : Part n) (B : Boundary n) (J : Part m) (T : Fin m → Part n) :=
  ∑ G, ν G * (clocks x).real {a | B.graph G a ∧ prescribed (graphStep G s a) S J T}

def queueMass (x : Row n) (q : ℝ) (s : Row m) (S : Part n)
    (B : Boundary n) (J : Part m) (T : Fin m → Part n) :=
  (clocks (fun i => q*x i)).real {a | B.queue a ∧ prescribed (queueStep x q s a) S J T}

lemma graph_partition (hx : ∀ i, 0 < x i) (ν : SimpleGraph (Fin n) → ℝ)
    (s : Row m) (S : Part n) (B : Boundary n) (hl : l ∈ J) (T : Fin m → Part n) :
    (∑ A ∈ S.powerset, graphMass x ν s S B J (Function.update T l A)) =
      graphMass x ν s S B (J.erase l) T := by
  let : IsProbabilityMeasure (clocks x) := is_prob hx
  unfold graphMass
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← mul_sum]
  exact congrArg (ν G * ·) (trace_partition (clocks x) (B.measurable_graph G)
    (measured_graph G s S) hl T)

lemma queue_partition (hx : ∀ i, 0 < x i) (hq : 0 < q)
    (s : Row m) (S : Part n) (B : Boundary n) (hl : l ∈ J) (T : Fin m → Part n) :
    (∑ A ∈ S.powerset, queueMass x q s S B J (Function.update T l A)) =
      queueMass x q s S B (J.erase l) T := by
  let : IsProbabilityMeasure (clocks (fun i => q*x i)) :=
    is_prob (fun i => mul_pos hq (hx i))
  exact trace_partition _ B.measurable_queue (measured_queue hx hq s S) hl T

lemma graph_inside (ν : SimpleGraph (Fin n) → ℝ) (hB : B.Valid x q S) (hl : l ∈ J)
    (hmax : ∀ j ∈ J, s j ≤ s l) (hT : T l ⊆ S) :
    graphMass x ν s S B J T =
      graphMass x ν s (T l) (B.restrict x q (s l) S (T l)) J T := by
  unfold graphMass
  refine sum_congr rfl fun G _ => congrArg (ν G * ·) (congrArg (clocks x).real ?_)
  ext a
  simp only [Set.mem_ofPred_eq]
  rw [graph_restrict G a hl hmax hT,← and_assoc]
  exact and_congr (Boundary.restrict_graph hB _ _ _ _) Iff.rfl

lemma queue_inside (hx : ∀ i, 0 < x i) (hq : 0 < q) (hB : B.Valid x q S) (hl : l ∈ J)
    (hmax : ∀ j ∈ J, s j ≤ s l) (hT : T l ⊆ S) :
    queueMass x q s S B J T =
      queueMass x q s (T l) (B.restrict x q (s l) S (T l)) J T := by
  unfold queueMass
  apply congrArg (clocks (fun i => q*x i)).real
  ext a
  simp only [Set.mem_ofPred_eq]
  rw [queue_restrict (fun i => (hx i).le) hq a hl hmax hT,← and_assoc]
  exact and_congr (Boundary.restrict_queue hB _ _ _) Iff.rfl

lemma unreachable (x : Row n) (q : ℝ) (ν : SimpleGraph (Fin n) → ℝ) (s : Row m)
    (B : Boundary n) (hl : l ∈ J) (hT : ¬ T l ⊆ S) :
    graphMass x ν s S B J T = queueMass x q s S B J T := by
  have h (F : Fin m → Part n → Part n) : ¬prescribed F S J T := fun he =>
    hT ((he l hl) ▸ least_sub (F l) S)
  simp [graphMass,queueMass,h]

/-- At the largest requested level, condition on the least set by partitioning
the event. Proper least sets reduce the vertex set. The full least set is
determined by the marginal on the other levels and the proper cases. -/
lemma nested_law (hx : ∀ i, 0 < x i) (hq : 0 < q) (hν : EdgeLaw x q ν)
    (hs : ∀ j, 0 < s j) (S : Part n) (J : Part m) :
    ∀ B : Boundary n, B.Valid x q S → ∀ T : Fin m → Part n,
      graphMass x ν s S B J T = queueMass x q s S B J T := by
  induction S using Finset.strongInductionOn generalizing J with
  | _ S smaller =>
    induction J using Finset.strongInductionOn with
    | _ J fewer =>
      intro B hB T
      rcases J.eq_empty_or_nonempty with rfl|hne
      · simpa [graphMass,queueMass,prescribed] using Boundary.base hx hq hν hB
      obtain ⟨l,hl,hmax⟩ := J.exists_max_image s hne
      have hproper (U : Fin m → Part n) (hU : U l ⊂ S) :
          graphMass x ν s S B J U = queueMass x q s S B J U := by
        have hi := (Finset.ssubset_iff_subset_ne.mp hU).1
        rw [graph_inside ν hB hl hmax hi,queue_inside hx hq hB hl hmax hi]
        exact smaller _ hU J _ (Boundary.restrict_valid hx hq (hs l) hB hi) U
      by_cases hT : T l ⊆ S
      · by_cases he : T l = S
        · have hsums := (graph_partition hx ν s S B hl T).trans
            ((fewer _ (Finset.erase_ssubset hl) B hB T).trans
              (queue_partition hx hq s S B hl T).symm)
          have hf := full_weight
            (u := fun A => graphMass x ν s S B J (Function.update T l A))
            (v := fun A => queueMass x q s S B J (Function.update T l A))
            S hsums (fun A hA => hproper _ (by simpa using hA))
          rwa [show Function.update T l S = T by rw [← he,Function.update_eq_self]] at hf
        exact hproper T (Finset.ssubset_iff_subset_ne.mpr ⟨hT,he⟩)
      exact unreachable x q ν s B hl hT

def graphSets (G : SimpleGraph (Fin n)) (s : Row m) (a : Row n) (j : Fin m) :=
  reached G (marked a (s j))

def queueSets (x : Row n) (q : ℝ) (s : Row m) (a : Row n) (j : Fin m) :=
  least (queueStep x q s a j) univ

lemma joint_sets (hx : ∀ i, 0 < x i) (hq : 0 < q) (hν : EdgeLaw x q ν)
    (hs : ∀ j, 0 < s j) (T : Fin m → Part n) :
    (∑ G, ν G * (clocks x).real {a | graphSets G s a = T}) =
      (clocks (fun i => q*x i)).real {a | queueSets x q s a = T} := by
  have h := nested_law hx hq hν hs univ univ _ (Boundary.empty_valid x q _) T
  simp only [graphMass,queueMass,Boundary.graph,Boundary.queue,Boundary.empty,
    avoidsEdges,prescribed,graphStep,graph_least,notMem_empty,false_implies,implies_true,
    true_and,mem_univ,forall_true_left] at h
  simp only [funext_iff,graphSets,queueSets]
  exact h

end

end Entrance.Forward.Nested
