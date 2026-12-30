module

public import SparseColours.FixedCliqueDefs
public import SparseColours.FixedCorePeel
public import SparseColours.SurplusBound
public import SparseColours.VectorCore

/-! Equality cases for the minimum excess of a core. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Surplus

variable {V : Type} [Fintype V] {x : Multiset (Pair V)} {S A B : Finset V} {q u w : ℕ}

private lemma one_clique (hv : S.card = q+1) (he : (insideSet S x).card = (q+1).choose 2) :
    cliques q 1 S x := by
  refine ⟨{S},?_⟩
  simp [hv,he]

private lemma combine_cliques (h : Split x S A B) (hd : Disjoint A B)
    (ha : cliques q u A x) (hb : cliques q w B x) : cliques q (u+w) S x := by
  obtain ⟨F,hF,hA,hfd,hfc,hfe⟩ := ha
  obtain ⟨G,hG,hB,hgd,hgc,hge⟩ := hb
  have hc (U : Finset V) (hU : U ∈ F) (W : Finset V) (hW : W ∈ G) : Disjoint U W := by
    rw [← hA,← hB] at hd
    exact hd.mono (subset_biUnion_of_mem id hU) (subset_biUnion_of_mem id hW)
  have hd' : Disjoint F G := by
    refine disjoint_left.mpr fun U hu hw => ?_
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by rw [(hfc _ hu).1]; omega)
    exact disjoint_left.mp (hc _ hu _ hw) hv hv
  refine ⟨F ∪ G,by rw [card_union_of_disjoint hd',hF,hG],
    by rw [union_biUnion,hA,hB,h.union],?_,?_,?_⟩
  · intro U hu W hw hne
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hw with hw|hw
    · exact hfd U hu W hw hne
    · exact hc U hu W hw
    · exact (hc W hw U hu).symm
    · exact hgd U hu W hw hne
  · exact fun _ hu => (mem_union.mp hu).elim (hfc _) (hgc _)
  rw [h.edges,Multiset.card_add,hfe,hge,Nat.add_mul]

private lemma degree_part (ha : A ⊆ S) (hc : ClosedPart x S A) (hd : ∀ v ∈ S, q ≤ deg x S v) :
    ∀ v ∈ A, q ≤ deg x A v := by
  intro v hv
  refine (hd v (ha hv)).trans (card_le_card ?_)
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hc _ hv _ hw he,he⟩

private lemma edge_bound (hs : Simple x) (hd : ∀ v ∈ S, q ≤ deg x S v) :
    S.card*q ≤ 2*(insideSet S x).card := by
  have h := sum_le_sum hd
  rwa [sum_const,smul_eq_mul,degree_sum hs] at h

/-- In minimum degree three, excess is at least twice the minimum cost.
Equality requires a disjoint union of complete graphs of order four. -/
lemma three_cliques (hs : Simple x) (hd : ∀ v ∈ S, 3 ≤ deg x S v) :
    let t := opt 3 (insideSet S x)
    S.card+2*t ≤ (insideSet S x).card ∧
      (S.card+2*t = (insideSet S x).card → cliques 3 t S x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : Connected x S
    · by_cases h : S.Nonempty
      · obtain ⟨v,hv⟩ := h
        have hk := lt_of_le_of_lt (hd v hv) (deg_lt hv)
        have he := edge_bound hs hd
        have hb := (connected_bound 3 le_rfl hs hc).basic
        dsimp only
        refine ⟨by omega,fun h => ?_⟩
        have ht : opt 3 (insideSet S x) = 1 := by omega
        rw [ht]
        exact one_clique (by omega) (by change _ = 6; omega)
      rw [not_nonempty_iff_eq_empty.mp h]
      have hz := inside_small x (S:=∅) (by simp)
      simp [hz,zero_cost,cliques]
    obtain ⟨A,hA,ha,hcl⟩ := cut_of_disconnected hc
    have h := split_across hA.1 hcl
    have hdis : Disjoint A (S \ A) := disjoint_left.mpr fun _ hu hw => (mem_sdiff.mp hw).2 hu
    obtain ⟨h₁,h₁'⟩ := ih _ hA (degree_part hA.1 hcl hd)
    obtain ⟨h₂,h₂'⟩ := ih _ (sdiff_ssubset hA.1 ha)
      (degree_part sdiff_subset (closed_complement hcl) hd)
    have hcard := card_sdiff_add_card_eq_card hA.1
    dsimp only
    rw [h.costs 3,h.edges,Multiset.card_add]
    exact ⟨by omega,fun he => combine_cliques h hdis (h₁' (by omega)) (h₂' (by omega))⟩

private lemma proper_clique (hq : 3 ≤ q) (hs : Simple x)
    (hne : S.Nonempty) (hd : ∀ v ∈ S, q ≤ deg x S v)
    (he : (insideSet S x).card - S.card = paletteExcess q) : cliques q 1 S x := by
  obtain ⟨v,hv⟩ := hne
  have hk := lt_of_le_of_lt (hd v hv) (deg_lt hv)
  have h := edge_bound hs hd
  have hu : S.card*(q-2)+S.card*2 = S.card*q := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have hsize : S.card = q+1 := by
    by_contra hn
    have hlt := Nat.mul_lt_mul_of_pos_right (show q+1 < S.card by omega)
      (show 0 < q-2 by omega)
    unfold paletteExcess at he
    omega
  apply one_clique hsize
  rw [VectorLaw.clique_size hq]
  have hp := VectorLaw.excess_positive hq
  omega

/-- At minimum excess, failure of proper colouring forces the complete graph
on q+1 vertices. For three colours each necessary error forces a separate
complete graph on four vertices. -/
theorem classify
    (hp : ∀ q : ℕ, ∀ [NeZero q], 3 ≤ q → leastExcess q 1 = paletteExcess q)
    (ht : ∀ u : ℕ, 1 ≤ u → leastExcess 3 u = 2*u)
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u)
    (h : q = 3 ∨ u = 1) {V : Type} [Fintype V] (x : Multiset (Pair V))
    (hs : (x.map (fun e => ({e.val.1,e.val.2} : Finset V))).Nodup)
    (hf : u ≤ opt q x) (he : coreExcess q x = leastExcess q u) : cliques q u (core q x) x := by
  have hs' : Simple x := hs
  have hd : ∀ v ∈ core q x, q ≤ deg x (core q x) v := by
    intro v hv
    rw [deg_star hs' hv]
    exact core_degree hv
  rcases h with rfl|rfl
  · obtain ⟨hl,hc⟩ := three_cliques hs' hd
    rw [coreExcess,ht u hu] at he
    rw [core_retain] at hf
    have hcost : u = opt 3 (insideSet (core 3 x) x) := by omega
    rw [hcost]
    exact hc (by omega)
  · rw [hp q hq] at he
    exact proper_clique hq hs' (card_pos.mp (core_nonempty hu hf)) hd he

end SparseColours.Fixed
