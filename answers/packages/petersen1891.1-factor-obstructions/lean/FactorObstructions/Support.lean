module

public import FactorObstructions.OddParts

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

open SimpleGraph

lemma Fractional.support_matching (h : G.Fractional x) :
    ∃ M : (G.support x).Subgraph, M.IsPerfectMatching := by
  apply tutte.mpr
  intro U
  let H := (⊤ : (G.support x).Subgraph).deleteVerts U
  let := Fintype.ofFinite H.coe.oddComponents
  let C : H.coe.oddComponents → Finset V :=
    fun i => i.val.supp.toFinset.image Subtype.val
  have hc : G.Parts x U.toFinset C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      unfold C
      rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      exact i.property
    · intro i v hv
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      exact fun h => a.property.2 (Set.mem_toFinset.mp h)
    · intro i j v hv hv'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      obtain ⟨b, hb, he⟩ := mem_image.mp hv'
      obtain rfl : b = a := Subtype.ext he
      exact Subtype.ext (ConnectedComponent.eq_of_common_vertex
        (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb))
    intro i v u hv hu ha
    obtain ⟨a, h₁, rfl⟩ := mem_image.mp hv
    have hn : u ∉ U := fun h => hu (Set.mem_toFinset.mpr h)
    let b : H.verts := ⟨u, Set.mem_univ u, hn⟩
    have hadj : H.coe.Adj a b := by
      rw [Subgraph.coe_adj]
      exact Subgraph.deleteVerts_adj.mpr
        ⟨a.property.1, a.property.2, b.property.1, b.property.2,
          Subgraph.top_adj.mpr ha⟩
    exact mem_image.mpr ⟨b, Set.mem_toFinset.mpr
      (i.val.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp h₁) hadj), rfl⟩
  change ¬ U.ncard < H.coe.oddComponents.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_card H.coe.oddComponents]
  exact not_lt.mpr (hc.shortage h)

omit [Fintype E] [Fintype V] in
lemma hits_iff_of_hits (hn : u ≠ v) (hu : G.hits u e) (hv : G.hits v e) (t : V) :
    G.hits t e ↔ t ∈ ({u,v} : Finset V) := by
  simp only [hits, mem_insert, mem_singleton] at *
  rcases hu with h|h <;> rcases hv with h'|h'
  · exact (hn (h.symm.trans h')).elim
  · rw [h,h',eq_comm (a := u),eq_comm (a := v)]
  · rw [h,h',eq_comm (a := u),eq_comm (a := v),or_comm]
  exact (hn (h.symm.trans h')).elim

omit [Fintype E] in
lemma matching_from_support {N : (G.support x).Subgraph} (hN : N.IsPerfectMatching) :
    ∃ M, G.Matching x M := by
  have hm := Subgraph.isPerfectMatching_iff.mp hN
  choose p hp using fun v => (hm v).exists
  have hi (v : V) : p (p v) = v := (hm _).unique (hp _) (hp v).symm
  let F := {s : Finset V // ∃ e, 0 < x e ∧ ∀ u, G.hits u e ↔ u ∈ s}
  let key : V → F := fun v => ⟨{v, p v}, by
    obtain ⟨hn,e,hx,hu,hv⟩ := N.adj_sub (hp v)
    exact ⟨e,hx,hits_iff_of_hits hn hu hv⟩⟩
  let pick (s : F) := Classical.choose s.property
  let r (v : V) := pick (key v)
  have hr (v : V) : 0 < x (r v) ∧ ∀ u, G.hits u (r v) ↔ u ∈ ({v,p v} : Finset V) :=
    Classical.choose_spec (key v).property
  have he (v : V) : r (p v) = r v := by
    apply congrArg pick
    apply Subtype.ext
    change ({p v, p (p v)} : Finset V) = {v, p v}
    rw [hi, pair_comm]
  refine ⟨univ.image r, ?_, ?_⟩
  · intro e h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact (hr v).1
  intro v
  refine ⟨r v, ⟨mem_image.mpr ⟨v, mem_univ _, rfl⟩, (hr v).2 v |>.mpr (by simp)⟩, ?_⟩
  rintro e ⟨hm', hh⟩
  obtain ⟨u, _, rfl⟩ := mem_image.mp hm'
  rcases mem_insert.mp ((hr u).2 v |>.mp hh) with rfl|hv
  · rfl
  rw [mem_singleton.mp hv, he]

lemma Fractional.exists_matching (h : G.Fractional x) : ∃ M, G.Matching x M := by
  obtain ⟨_, hN⟩ := h.support_matching
  exact matching_from_support hN

end FactorObstructions.Graph
