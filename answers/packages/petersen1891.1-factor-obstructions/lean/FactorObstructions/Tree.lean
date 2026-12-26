module

public import FactorObstructions.Root

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

namespace Root

variable {r : V} (t : G.Root r)

def Reach (t : G.Root r) (v : V) := ∀ P : Finset V → Prop,
  P (G.block r) → (∀ e, P (G.block (t.tail e)) → P (G.block (t.head e))) → P (G.block v)

include t

lemma start : t.Reach r := fun _ h _ => h

lemma follow (e : G.bridges) (h : t.Reach (t.tail e)) : t.Reach (t.head e) :=
  fun P hp hf => hf e (h P hp hf)

lemma previous (hv : t.Reach v) : G.block v = G.block r ∨
    ∃ e, t.Reach (t.tail e) ∧ G.block v = G.block (t.head e) := by
  apply hv (fun B => B = G.block r ∨ ∃ e, t.Reach (t.tail e) ∧ B = G.block (t.head e))
  · exact .inl rfl
  intro e h
  refine .inr ⟨e,?_,rfl⟩
  rcases h with h|⟨f,hf,he⟩
  · intro P hp _
    exact h.symm ▸ hp
  intro P hp hs
  exact he.symm ▸ t.follow f hf P hp hs

lemma reach_all (gc : G.Connected) (u : V) : t.Reach u := by
  let S := univ.filter t.Reach
  have hs (v) : v ∈ S ↔ t.Reach v := by simp [S]
  have hc : G.cut S = ∅ := by
    ext a
    simp only [mem_cut,crosses,hs,notMem_empty,iff_false,not_not]
    by_cases h : G.IsBridge a
    · let e : G.bridges := ⟨a,mem_bridges.mpr h⟩
      have he : t.Reach (t.head e) ↔ t.Reach (t.tail e) := by
        refine ⟨fun hh => ?_,t.follow e⟩
        rcases t.previous hh with hr|⟨f,hf,hf'⟩
        · exact (t.different_from_root _ hr).elim
        obtain rfl : e = f := t.injective gc hf'
        exact hf
      rcases t.ends e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at he
      · exact he
      exact he.symm
    have ht := not_not.mp (mt bridge_iff.mpr h)
    simp only [Reach,ht]
  exact (hs u).mp ((gc S ⟨_,(hs r).mpr t.start⟩ hc).symm ▸ mem_univ _)

lemma list_eq (gc : G.Connected) :
    G.blocks = insert (G.block r) (univ.image fun e => G.block (t.head e)) := by
  ext S
  simp only [mem_insert,mem_image,mem_univ,true_and]
  constructor
  · intro hs
    obtain ⟨u,hu⟩ := blocks_nonempty hs
    rw [blocks_eq hs hu]
    rcases t.previous (t.reach_all gc u) with h|⟨e,_,he⟩
    · exact .inl h
    exact .inr ⟨e,he.symm⟩
  rintro (rfl|⟨e,rfl⟩) <;> exact G.block_mem _

end Root

lemma tree_size (gc : G.Connected) (r : V) : G.blocks.card = G.bridges.card + 1 := by
  obtain ⟨t⟩ := G.root_exists r
  have hn : G.block r ∉ univ.image (fun e => G.block (t.head e)) := by
    intro hh
    obtain ⟨e,_,he⟩ := mem_image.mp hh
    exact t.different_from_root _ he
  rw [t.list_eq gc,card_insert_of_notMem hn,
    card_image_of_injective _ (t.injective gc),card_univ,Fintype.card_coe]

end FactorObstructions.Graph
