module

public import CostBases.Bases

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CostBases

variable {A V : Type}

private lemma circuit_spans {M : Matroid A} {tag : A → V}
    (he : M.E = Set.univ) (hc : Clones M tag) {C} (h : M.IsCircuit C) :
    tag ⁻¹' (tag '' C) ⊆ M.closure C := by
  rintro y ⟨x,hx,t⟩
  by_cases hy : y ∈ C
  · exact M.subset_closure C h.dep.subset_ground hy
  have dep : M.Dep (insert y (C \ {x})) := by
    apply (Matroid.not_indep_iff (by rw [he]; exact Set.subset_univ _)).mp
    intro i
    obtain ⟨B,b,d⟩ := i.exists_isBase_superset
    have incl : C \ {x} ⊆ B := fun _ hz => d (Set.mem_insert_of_mem _ hz)
    have nx : x ∉ B := by
      intro k
      apply h.not_indep
      apply b.indep.subset
      intro z hz
      by_cases e : z = x
      · exact e.symm ▸ k
      exact incl ⟨hz,e⟩
    have step := hc B b y (d (Set.mem_insert _ _)) x nx t.symm
    apply h.not_indep
    apply step.indep.subset
    intro z hz
    by_cases e : z = x
    · exact Set.mem_insert_iff.mpr (Or.inl e)
    exact Set.mem_insert_iff.mpr (.inr ⟨incl ⟨hz,e⟩,fun q => hy ((Set.mem_singleton_iff.mp q) ▸ hz)⟩)
  exact M.closure_subset_closure Set.sdiff_subset
    (((h.sdiff_singleton_indep hx).insert_dep_iff.mp dep).1)

/-- Rank inequalities on unions of interchangeable classes characterize all bases. See `thm:projection`. -/
theorem projection (A V : Type) [Fintype A] (M : Matroid A) (tag : A → V)
    (he : M.E = Set.univ) (hc : Clones M tag) :
    (∀ X Y : Set V, M.eRk (tag ⁻¹' (X ∩ Y)) + M.eRk (tag ⁻¹' (X ∪ Y)) ≤
      M.eRk (tag ⁻¹' X) + M.eRk (tag ⁻¹' Y)) ∧
    ∀ D : Set A, M.IsBase D ↔ D.encard = M.eRank ∧
      ∀ X : Set V, (D ∩ (tag ⁻¹' X)).encard ≤ M.eRk (tag ⁻¹' X) := by
  refine ⟨fun X Y => M.eRk_inter_add_eRk_union_le (tag ⁻¹' X) (tag ⁻¹' Y),?_⟩
  intro D
  constructor
  · intro b
    refine ⟨b.encard_eq_eRank,fun X => ?_⟩
    exact (b.indep.subset Set.inter_subset_left).encard_le_eRk_of_subset Set.inter_subset_right
  rintro ⟨eq,k⟩
  have h : M.Indep D := by
    by_contra n
    obtain ⟨C,s,b⟩ := ((Matroid.not_indep_iff
      (show D ⊆ M.E by rw [he]; exact Set.subset_univ _)).mp n).exists_isCircuit_subset
    have d : C ⊆ D ∩ (tag ⁻¹' (tag '' C)) := fun x hx => ⟨s hx,x,hx,rfl⟩
    have u := M.eRk_mono (circuit_spans he hc b)
    rw [M.eRk_closure_eq] at u
    exact (not_lt_of_ge (((Set.encard_mono d).trans (k _)).trans u)) b.dep.eRk_lt_encard
  exact h.isBase_of_eRk_ge (Set.toFinite _) (by rw [h.eRk_eq_encard,eq])

end CostBases
