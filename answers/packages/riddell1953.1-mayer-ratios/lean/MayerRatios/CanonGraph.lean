module

public import MayerRatios.CanonComponent

@[expose] public section

namespace MayerRatios.Canon

open Finset SimpleGraph Graft Test
open Test.Block (inner Inside unrooted_sides mem_side)
open scoped Classical
noncomputable section

variable {d : ℕ} {ι κ : Type} {f : Space d → ℝ}

def pair (f : Space d → ℝ) (x : ι → Space d) (e : Sym2 ι) : ℝ :=
  -f (x e.out.1 - x e.out.2)

lemma pair_eq (hf : Repulsive f) (x : ι → Space d) (i j : ι) :
    pair f x s(i,j) = -f (x i - x j) := by
  unfold pair
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(i,j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,← neg_sub,hf.even]

lemma pair_map (hf : Repulsive f) (e : ι ↪ κ) (x : ι → Space d) (y : κ → Space d)
    (h : ∀ i, y (e i) = x i) (j : Sym2 ι) : pair f y (e.sym2Map j) = pair f x j := by
  induction j using Sym2.ind with
  | _ a b =>
    rw [Function.Embedding.sym2Map_apply,Sym2.map_mk,pair_eq hf,pair_eq hf,h,h]

lemma mapped_disjoint (s : Finset ι) (A : Finset (Sym2 (Inside s))) (B : Finset (Sym2 (Trunk s))) :
    Disjoint (A.map (inner s).sym2Map) (B.map (other s).sym2Map) := by
  refine disjoint_left.mpr fun e ha hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_map.mp ha
  obtain ⟨b,_,he⟩ := mem_map.mp hb
  induction a using Sym2.ind with
  | _ u v =>
    induction b using Sym2.ind with
    | _ w z =>
      rw [Function.Embedding.sym2Map_apply,Function.Embedding.sym2Map_apply,Sym2.map_mk,
        Sym2.map_mk] at he
      rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩ <;> exact other_ne_inner _ _ _ h

variable [Fintype ι]

def contribution (f : Space d → ℝ) (x : ι → Space d) (G : SimpleGraph ι) :=
  ∏ e ∈ G.edgeFinset, pair f x e

lemma boltzmann_product (f : Space d → ℝ) (x : ι → Space d) :
    boltzmann f x = ∏ e ∈ (⊤ : SimpleGraph ι).edgeFinset, (1 + pair f x e) := by
  simp only [boltzmann,pair,sub_eq_add_neg]

private def fromPairs (E : Finset (Sym2 ι)) : SimpleGraph ι := fromEdgeSet ↑E

private lemma edge_recovery {E : Finset (Sym2 ι)} (hE : E ⊆ (⊤ : SimpleGraph ι).edgeFinset) :
    (fromPairs E).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset,fromPairs,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet,mem_coe]
  exact ⟨And.left,fun he => ⟨he, (⊤ : SimpleGraph ι).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp (hE he))⟩⟩

/-- The expansion selects a subset of the unordered pairs of distinct labels. -/
lemma expand (f : Space d → ℝ) (x : ι → Space d) :
    boltzmann f x = ∑ G ∈ allGraphs ι, contribution f x G := by
  rw [boltzmann_product,prod_one_add,allGraphs]
  refine sum_bij' (fun E _ => fromPairs E) (fun G _ => G.edgeFinset)
    (fun _ _ => mem_univ _) (fun G _ => mem_powerset.mpr (edgeFinset_mono le_top)) ?_ ?_ ?_
  · intro E hE
    exact edge_recovery (mem_powerset.mp hE)
  · intro G _
    rw [fromPairs,coe_edgeFinset,fromEdgeSet_edgeSet]
  intro E hE
  exact prod_congr (edge_recovery (mem_powerset.mp hE)).symm (fun _ _ => rfl)

lemma boltzmann_equiv [Fintype κ] (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (hf : Repulsive f) : boltzmann f y = boltzmann f x := by
  have hm : (⊤ : SimpleGraph κ).edgeFinset =
      (⊤ : SimpleGraph ι).edgeFinset.map e.toEmbedding.sym2Map := by
    rw [← Finset.coe_inj]
    push_cast
    rw [← edgeSet_map,SimpleGraph.map_top (f := e.toEmbedding) e.surjective]
  rw [boltzmann_product,boltzmann_product,hm,prod_map]
  exact prod_congr rfl fun j _ => congrArg (1 + ·) (pair_map hf e.toEmbedding x y he j)

lemma translated (f : Space d → ℝ) (x : Option ι → Space d) (A : SimpleGraph (Option ι)) :
    contribution f x A = graphKernel f A (fun j => x (some j) - x none) := by
  have h (v : Option ι) : pinned (fun j => x (some j) - x none) v = x v - x none := by
    cases v with
    | none => rw [sub_self]; rfl
    | some j => rfl
  apply prod_congr rfl
  intro j _
  rw [pair,bondFactor,h,h,sub_sub_sub_cancel_right]

lemma combine_edges (s : Finset ι) (A : SimpleGraph (Inside s)) (B : SimpleGraph (Trunk s)) :
    (combine s A B).edgeFinset =
      A.edgeFinset.map (inner s).sym2Map ∪ B.edgeFinset.map (other s).sym2Map := by
  ext e
  rw [mem_edgeFinset,combine]
  simp only [mem_edgeFinset,edgeSet_sup,Set.mem_union,edgeSet_map,Set.mem_image,mem_union,mem_map]

lemma combine_contribution (hf : Repulsive f) (s : Finset ι) (x : Option ι → Space d)
    (A : SimpleGraph (Inside s)) (B : SimpleGraph (Trunk s)) :
    contribution f x (combine s A B) =
      graphKernel f A (fun j => first s x (some j) - first s x none) *
      contribution f (rest s x) B := by
  rw [← translated,contribution,combine_edges,prod_union (mapped_disjoint s _ _),prod_map,prod_map]
  simp only [contribution,pair_map hf (inner s) (first s x) x (fun _ => rfl),
    pair_map hf (other s) (rest s x) x (fun _ => rfl)]

lemma decomposition (hf : Repulsive f) (x : Option ι → Space d) :
    boltzmann f x = ∑ s : Finset ι,
      connectedKernel (Branch s) f (fun j => first s x (some j) - first s x none) *
      boltzmann f (rest s x) := by
  rw [expand]
  refine (sum_fiberwise _ marked (contribution f x)).symm.trans ?_
  refine sum_congr rfl fun s _ => ?_
  rw [marked_sum,connectedKernel,expand,sum_mul_sum]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => combine_contribution hf s x A B

end
end MayerRatios.Canon
