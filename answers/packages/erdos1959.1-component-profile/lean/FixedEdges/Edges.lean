module

public import FixedEdges.Profile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform sampling of unordered nonloop edges. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {n m : ℕ}

abbrev pairs (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeFinset

lemma card_pairs (n : ℕ) : (pairs n).card = n.choose 2 := by
  rw [pairs, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

lemma edge_card (G : SimpleGraph (Fin n)) : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

lemma edges_sub (G : SimpleGraph (Fin n)) : G.edgeFinset ⊆ pairs n :=
  edgeFinset_subset_edgeFinset.mpr le_top

lemma graph_edges {G : SimpleGraph (Fin n)} (h : G ∈ graphs n m) :
    G.edgeFinset.card = m := by
  rw [edge_card]
  exact (mem_filter.mp h).2

lemma from_edges {s : Finset (Sym2 (Fin n))} (hs : s ⊆ pairs n)
    (G : SimpleGraph (Fin n)) (h : G = fromEdgeSet s) : G.edgeFinset = s := by
  apply Finset.coe_injective
  rw [coe_edgeFinset, edgeSet_eq_iff]
  exact ⟨h, Set.disjoint_left.mpr fun _ hg => not_isDiag_of_mem_edgeFinset (hs hg)⟩

/-- Cardinality of the fixed-edge sample space. -/
theorem graph_count (n m : ℕ) :
    (graphs n m).card = (n.choose 2).choose m := by
  rw [← card_pairs, ← card_powersetCard]
  apply card_bij (fun G _ => G.edgeFinset)
  · exact fun G h => mem_powersetCard.mpr ⟨edges_sub G, graph_edges h⟩
  · exact fun _ _ _ _ h => edgeFinset_inj.mp h
  · intro s hs
    obtain ⟨h, h'⟩ := mem_powersetCard.mp hs
    let G := fromEdgeSet (s : Set (Sym2 (Fin n)))
    have hg := from_edges h G rfl
    refine ⟨G, mem_filter.mpr ⟨mem_univ _, ?_⟩, hg⟩
    rw [← edge_card, hg, h']

/-- The exact probability of an unordered component profile. -/
theorem profile_law {I : Type} [Fintype I] (k e : I → ℕ) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (hm : ∑ i, e i = m) :
    prob n m (profile k e) =
      ((Nat.factorial n * ∏ i, connectedCount (k i) (e i) : ℕ) : ℝ) /
      (((n.choose 2).choose m * (repeats k e * ∏ i, Nat.factorial (k i)) : ℕ) : ℝ) := by
  unfold prob
  rw [← profile_count k e hk hn hm, graph_count]
  have hr : 0 < repeats k e * ∏ i, Nat.factorial (k i) :=
    Nat.mul_pos (prod_pos (fun _ _ => Nat.factorial_pos _)) (prod_pos (fun _ _ => Nat.factorial_pos _))
  rw [Nat.cast_mul, Nat.cast_mul ((n.choose 2).choose m), mul_div_mul_right _ _ (by exact_mod_cast hr.ne')]

lemma specified_edges (s : Finset (Sym2 (Fin n))) (hs : s ⊆ pairs n) (m : ℕ) :
    ((graphs n m).filter (fun G => s ⊆ G.edgeFinset)).card ≤
      (n.choose 2 - s.card).choose (m - s.card) := by
  rw [← card_pairs, ← card_sdiff_of_subset hs, ← card_powersetCard]
  apply card_le_card_of_injOn (fun G => G.edgeFinset \ s)
  · intro G h
    obtain ⟨hg, ht⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (edges_sub G) (Subset.refl _),
      by rw [card_sdiff_of_subset ht, graph_edges hg]⟩
  · intro G hg H hh h
    apply edgeFinset_inj.mp
    have he := congrArg (fun a => a ∪ s) h
    simpa only [sdiff_union_of_subset (mem_filter.mp hg).2,
      sdiff_union_of_subset (mem_filter.mp hh).2] using he

end FixedEdges
