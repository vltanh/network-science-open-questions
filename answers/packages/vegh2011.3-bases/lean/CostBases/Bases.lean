module

public import CostBases.Swap

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CostBases

variable {A V : Type}

/-- With mandatory vertices the best covered sets are bases of a matroid. See `thm:bases`. -/
theorem bases (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) (hv : ∃ f, Valid S L f) :
    ∃ M : Matroid A, M.E = Set.univ ∧ ∀ B, M.IsBase B ↔ Attained S L w B := by
  let F := univ.filter (Valid S L)
  obtain ⟨j,hj⟩ := hv
  obtain ⟨f,hf,mf⟩ := F.exists_min_image (price w) ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let G := F.filter fun k => price w k = price w f
  obtain ⟨g,hg,mg⟩ := G.exists_min_image (fun k => #(moved k)) ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩
  obtain ⟨t,e⟩ := mem_filter.mp hg
  have b : Best S L w g := by
    refine ⟨(mem_filter.mp t).2,fun k h => ?_⟩
    have u : k ∈ F := mem_filter.mpr ⟨mem_univ _,h⟩
    exact ⟨e.trans_le (mf k u),fun d => mg k (mem_filter.mpr ⟨u,d.symm.trans e⟩)⟩
  have ex : ∃ B, Attained S L w B := ⟨_,g,b,rfl⟩
  exact ⟨Matroid.ofIsBaseOfFinite (Set.finite_univ) _ ex (exchange A S L w)
    (fun _ _ => Set.subset_univ _),rfl,fun _ => Iff.rfl⟩

end CostBases
