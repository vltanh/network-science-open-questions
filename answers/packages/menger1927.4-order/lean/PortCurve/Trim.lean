module

public import PortCurve.Collar

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


/-- The edge boundary function is posimodular. See `lem:cuts`. -/
theorem posimodular {V E : Type} [Fintype E] (e : E → V × V) (S T : Set V) :
    width e (S \ T) + width e (T \ S) ≤ width e S + width e T := by
  unfold width
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : (e i).1 ∈ S <;> by_cases b : (e i).1 ∈ T <;>
    by_cases c : (e i).2 ∈ S <;> by_cases d : (e i).2 ∈ T <;>
    simp [crosses, a, b, c, d]

/-- A finite cover can be trimmed without increasing its common edge boundary bound. See `lem:trim`. -/
theorem trim {V E ι : Type} [Fintype E] [Finite V] [Fintype ι] (e : E → V × V)
    (b : ℕ) (S : ι → Set V) (h : ∀ i, width e (S i) ≤ b) :
    ∃ T : ι → Set V, (⋃ i, T i) = (⋃ i, S i) ∧ (∀ i, T i ⊆ S i ∧ width e (T i) ≤ b) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  let allowed : Set (ι → Set V) := {T | (⋃ i, T i) = (⋃ i, S i) ∧
    ∀ i, T i ⊆ S i ∧ width e (T i) ≤ b}
  let size := fun T : ι → Set V => ∑ i, (T i).ncard
  obtain ⟨T, ⟨cover, cost⟩, opt⟩ := exists_min_image allowed size (toFinite _) <|
    ⟨S, rfl, fun i => ⟨Subset.rfl, h i⟩⟩
  have drop : ∀ i j, i ≠ j → width e (T i \ T j) ≤ b → Disjoint (T i) (T j) := by
    intro i j ne ok
    refine disjoint_left.mpr fun x xi xj => ?_
    let R := Function.update T i (T i \ T j)
    have sub : ∀ a, R a ⊆ T a := by
      intro a
      by_cases k : a = i
      · subst a
        simp [R]
      · rw [show R a = T a from Function.update_of_ne k _ _]
    have yes : R ∈ allowed := by
      constructor
      · rw [← cover]
        refine Subset.antisymm (iUnion_mono sub) ?_
        intro y m
        obtain ⟨a, ha⟩ := mem_iUnion.mp m
        by_cases ja : y ∈ T j
        · exact mem_iUnion.mpr ⟨j, by simpa [R, ne.symm]⟩
        by_cases k : a = i
        · subst a
          exact mem_iUnion.mpr ⟨i, by simpa [R] using And.intro ha ja⟩
        · exact mem_iUnion.mpr ⟨a, by simpa [R, k]⟩
      · intro a
        refine ⟨(sub a).trans (cost a).1, ?_⟩
        by_cases k : a = i
        · subst a
          simpa [R] using ok
        · simpa [R, k] using (cost a).2
    apply (opt R yes).not_gt
    apply Finset.sum_lt_sum (fun a _ => ncard_le_ncard (sub a))
    refine ⟨i, Finset.mem_univ _, ncard_lt_ncard ((ssubset_iff_of_subset (sub i)).mpr ?_)⟩
    exact ⟨x, xi, by simp [R, xj]⟩
  refine ⟨T, cover, cost, fun i j ne => ?_⟩
  by_cases c : width e (T i \ T j) ≤ b
  · exact drop i j ne c
  have t := (posimodular e (T i) (T j)).trans (add_le_add (cost i).2 (cost j).2)
  exact (drop j i ne.symm (by omega)).symm

end PortCurve
