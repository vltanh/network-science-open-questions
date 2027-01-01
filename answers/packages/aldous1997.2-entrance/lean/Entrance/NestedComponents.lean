module

public import Entrance.NestedGroups

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {n m : ℕ} {x : Row n} {s : Row m} {q : ℝ} {ν : SimpleGraph (Fin n) → ℝ}

def label (G : SimpleGraph (Fin n)) (i : Fin n) :=
  (Fintype.equivFin G.ConnectedComponent) (G.connectedComponentMk i)

lemma label_onto (G : SimpleGraph (Fin n)) : Function.Surjective (label G) := by
  intro j
  let e := Fintype.equivFin G.ConnectedComponent
  obtain ⟨i,hi⟩ := (e.symm j).exists_rep
  exact ⟨i,(congrArg e hi).trans (e.apply_symm_apply j)⟩

lemma label_mass (G : SimpleGraph (Fin n)) (x : Row n) (M : Part n) :
    (∑ i ∈ reached G M, x i) = ∑ j ∈ M.image (label G), componentRow x G j := by
  change _ = ∑ j ∈ M.image (label G), group x (label G) j
  rw [group_mass]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [reached,mem_filter,mem_univ,true_and,mem_image,label,Equiv.apply_eq_iff_eq,
    SimpleGraph.ConnectedComponent.eq]

def values (x : Row n) (F : Row m → ℝ) (T : Fin m → Part n) :=
  F (fun j => ∑ i ∈ T j, x i)

lemma graph_integral (hx : ∀ i, 0 < x i) (hs : ∀ j, 0 < s j)
    (G : SimpleGraph (Fin n)) (F : Row m → ℝ) :
    (∫ a, F (fun j => work (componentRow x G) a (s j)) ∂clocks (componentRow x G)) =
      ∫ a, values x F (graphSets G s a) ∂clocks x := by
  have h := grouped_integral hx (label_onto G) hs (values (componentRow x G) F)
  refine h.symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun a => congrArg F (funext fun j => ?_)
  exact (label_mass G x _).symm

lemma queue_integral (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : ∀ j, 0 < s j) (F : Row m → ℝ) :
    (∫ a, F (fun j => reading x q a (s j)) ∂clocks (fun i => q*x i)) =
      ∫ a, values x F (queueSets x q s a) ∂clocks (fun i => q*x i) := by
  have h : ∀ᵐ a ∂clocks (fun i => q*x i), ∀ j, avoidsEnds x q (s j) a :=
    ae_all_iff.mpr fun j => service_ties_null hx hq _
  apply integral_congr_ae
  filter_upwards [h] with a ha
  apply congrArg F
  funext j
  obtain ⟨h₁,h₂⟩ := stop_least (fun i => (hx i).le) hq (hs j) (ha j)
  simp only [queueSets,queueStep,h₁,reading,h₂]

lemma integral_identity (hx : ∀ i, 0 < x i) (hq : 0 < q) (hν : EdgeLaw x q ν)
    (hs : ∀ j, 0 < s j) (F : Row m → ℝ) :
    (∑ G, ν G * ∫ a, values x F (graphSets G s a) ∂clocks x) =
      ∫ a, values x F (queueSets x q s a) ∂clocks (fun i => q*x i) := by
  let : IsProbabilityMeasure (clocks x) := is_prob hx
  let : IsProbabilityMeasure (clocks (fun i => q*x i)) := is_prob (fun i => mul_pos hq (hx i))
  simp_rw [integral_fibers _ _ (graph_fibers _ s),integral_fibers _ _ (queue_fibers hx hq s),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← joint_sets hx hq hν hs T,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end

end Entrance.Forward.Nested
