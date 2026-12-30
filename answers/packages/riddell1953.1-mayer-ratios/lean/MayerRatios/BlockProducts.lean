module

public import MayerRatios.BlockFactors

@[expose] public section

namespace MayerRatios.Test.Block

open Finset SimpleGraph Graft
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f : Space d → ℝ}

variable (s : Finset ι)

private lemma internal_disjoint (A : Finset (Sym2 (Inside s))) (B : Finset (Sym2 (Outside s))) :
    Disjoint (A.map (left s).sym2Map) (B.map (right s).sym2Map) := by
  refine disjoint_left.mpr fun e hA hB => ?_
  obtain ⟨a,_,rfl⟩ := mem_map.mp hA
  obtain ⟨b,_,he⟩ := mem_map.mp hB
  induction a using Sym2.ind with
  | _ u v =>
    induction b using Sym2.ind with
    | _ w z =>
      rw [Function.Embedding.sym2Map_apply,Function.Embedding.sym2Map_apply,Sym2.map_mk,
        Sym2.map_mk] at he
      rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩ <;> exact right_ne_left _ _ _ h

private lemma contacts_disjoint (A : Finset (Sym2 (Inside s))) (B : Finset (Sym2 (Outside s)))
    (U : Finset (Inside s)) :
    Disjoint (A.map (left s).sym2Map ∪ B.map (right s).sym2Map) (U.image (spoke s)) := by
  refine disjoint_left.mpr fun e hm hu => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  rcases mem_union.mp hm with hA|hB
  · obtain ⟨b,_,he⟩ := mem_map.mp hA
    induction b using Sym2.ind with
    | _ u v =>
      rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,spoke] at he
      rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨_,h⟩ <;> exact left_ne_root _ _ h
  · obtain ⟨b,_,he⟩ := mem_map.mp hB
    induction b using Sym2.ind with
    | _ u v =>
      rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,spoke] at he
      rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩ <;> exact right_ne_left _ _ _ h

variable [Fintype ι]

private lemma ray_edges (U : Finset (Inside s)) : (rays s U).edgeFinset = U.image (spoke s) := by
  ext e
  rw [mem_edgeFinset,rays,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet,mem_coe]
  refine ⟨And.left,fun he => ⟨he,?_⟩⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact mt Sym2.mk_isDiag_iff.mp (root_ne_left s a)

lemma assembled_edges (A : SimpleGraph (Inside s)) (B : SimpleGraph (Outside s))
    (U : Finset (Inside s)) :
    (assemble s A B U).edgeFinset =
      A.edgeFinset.map (left s).sym2Map ∪ B.edgeFinset.map (right s).sym2Map ∪ U.image (spoke s) := by
  ext e
  have hr : e ∈ (rays s U).edgeSet ↔ e ∈ U.image (spoke s) := by
    rw [← mem_edgeFinset,ray_edges]
  rw [mem_edgeFinset,assemble]
  simp only [mem_edgeFinset,edgeSet_sup,Set.mem_union,edgeSet_map,Set.mem_image,
    mem_union,mem_map,hr]

/-- The factors on the two induced graphs and on the contacts are disjoint. -/
lemma assembled_product (hf : Repulsive f) (g : Space d → ℝ) (x : Option ι → Space d)
    (A : SimpleGraph (Inside s)) (B : SimpleGraph (Outside s)) (U : Finset (Inside s)) :
    (∏ e ∈ (assemble s A B U).edgeFinset, edgeWeight f g x e) =
      graphKernel f A (fun j => first s x (some j) - first s x none) *
      (∏ e ∈ B.edgeFinset, edgeWeight f g (rest s x) e) *
      ∏ a ∈ U, -(f (first s x a) * g (first s x a)) := by
  rw [assembled_edges,prod_union (contacts_disjoint s _ _ _),
    prod_union (internal_disjoint s _ _), prod_map,prod_map,prod_image (spoke_injective s).injOn]
  simp only [edgeWeight_left s x hf,edgeWeight_right s x hf,edgeWeight_spoke s x hf,graphKernel]

end
end MayerRatios.Test.Block
