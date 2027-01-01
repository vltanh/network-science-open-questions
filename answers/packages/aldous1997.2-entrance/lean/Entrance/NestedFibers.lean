module

public import Entrance.NestedInduction

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {Ω Ω' I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype I]

lemma integral_fibers (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → I) (hg : ∀ i, MeasurableSet {ω | g ω = i}) (F : I → ℝ) :
    (∫ ω, F (g ω) ∂μ) = ∑ i, μ.real {ω | g ω = i} * F i := by
  let f := fun i => {ω | g ω = i}.indicator (fun _ => F i)
  have hf (i) : Integrable (f i) μ := (integrable_const _).indicator (hg i)
  have he (ω) : F (g ω) = ∑ i, f i ω := by simp [f,Set.indicator]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  exact sum_congr rfl fun i _ => integral_indicator_const _ (hg i)

lemma fibers_pi {J K : Type} [Fintype J] {g : Ω → J → K}
    (hg : ∀ j k, MeasurableSet {ω | g ω j = k}) (u : J → K) :
    MeasurableSet {ω | g ω = u} := by
  simp only [funext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => hg j (u j)

lemma finite_inversion [PartialOrder I] {u v : I → ℝ}
    (h : ∀ a, ∑ b with b ≤ a, u b = ∑ b with b ≤ a, v b) (a : I) :
    u a = v a := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    let D := univ.filter fun b => b ≤ a
    have ha : a ∈ D := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have he : (∑ b ∈ D.erase a, u b) = ∑ b ∈ D.erase a, v b := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact ih b (lt_of_le_of_ne (mem_filter.mp hb).2 hne)
    have hs : ∑ b ∈ D, u b = ∑ b ∈ D, v b := h a
    rw [← sum_erase_add _ _ ha,← sum_erase_add _ v ha,he] at hs
    exact add_left_cancel hs

lemma fibers_of_lower [PartialOrder I] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Ω → I) (g' : Ω' → I)
    (hg : ∀ i, MeasurableSet {ω | g ω = i}) (hg' : ∀ i, MeasurableSet {ω | g' ω = i})
    (h : ∀ a, μ.real {ω | g ω ≤ a} = ν.real {ω | g' ω ≤ a}) (a : I) :
    μ.real {ω | g ω = a} = ν.real {ω | g' ω = a} := by
  apply finite_inversion (u := fun i => μ.real {ω | g ω = i})
    (v := fun i => ν.real {ω | g' ω = i})
  intro b
  rw [law_fibers μ g hg,law_fibers ν g' hg']
  simpa only [mem_filter,mem_univ,true_and] using h b

variable {n m : ℕ}

lemma graph_fibers (G : SimpleGraph (Fin n)) (s : Row m) (T : Fin m → Part n) :
    MeasurableSet {a | graphSets G s a = T} := by
  apply fibers_pi
  intro j A
  simpa only [graphStep,graph_least,graphSets] using measured_graph G s univ j A

lemma queue_fibers {x : Row n} {q : ℝ} (hx : ∀ i, 0 < x i) (hq : 0 < q)
    (s : Row m) (T : Fin m → Part n) :
    MeasurableSet {a | queueSets x q s a = T} :=
  fibers_pi (measured_queue hx hq s univ) T

end

end Entrance.Forward.Nested
