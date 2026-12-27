module

public import FrontierDepth.Process
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

/-- A maximal connected induced subgraph meeting Seidman's minimum degree. -/
def Piece (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ Pass G 0 k S ∧
    ∀ T : Finset V, S ⊆ T → (G.induce (T : Set V)).Connected → Pass G 0 k T → S = T

omit [Fintype V] in
private lemma point_connected (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  rw [coe_singleton, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v,rfl⟩,?_⟩
  intro x
  have h : (⟨v,rfl⟩ : ({v} : Set V)) = x := Subtype.ext x.property.symm
  rw [h]

/-- The degree formulation gives the union of the source's connected cores. -/
theorem mem_core_iff_piece (G : SimpleGraph V) (k : ℕ) (v : V) :
    v ∈ core G k ↔ ∃ S, v ∈ S ∧ Piece G k S := by
  constructor
  · intro hv
    let family := univ.filter fun S : Finset V ↦
      v ∈ S ∧ S ⊆ core G k ∧ (G.induce (S : Set V)).Connected
    have mem (S : Finset V) : S ∈ family ↔
        v ∈ S ∧ S ⊆ core G k ∧ (G.induce (S : Set V)).Connected := by
      simp [family]
    have ne : family.Nonempty :=
      ⟨{v},(mem _).mpr ⟨mem_singleton_self _,singleton_subset_iff.mpr hv,point_connected ..⟩⟩
    obtain ⟨S,u,best⟩ := exists_max_image family card ne
    obtain ⟨vs,sub,conn⟩ := (mem _).mp u
    have eq (T : Finset V) (st : S ⊆ T) (c : (G.induce (T : Set V)).Connected)
        (tc : T ⊆ core G k) : S = T :=
      eq_of_subset_of_card_le st (best T ((mem _).mpr ⟨st vs,tc,c⟩))
    refine ⟨S,vs,conn,?_,fun T st c p ↦ eq T st c p.subset⟩
    intro x hx
    have keep : (core G k).filter (G.Adj x) ⊆ S.filter (G.Adj x) := by
      intro y hy
      obtain ⟨yc,e⟩ := mem_filter.mp hy
      have joined : (G.induce ((S ∪ {x,y} : Finset V) : Set V)).Connected := by
        rw [coe_union,coe_insert,coe_singleton]
        exact SimpleGraph.induce_union_connected conn.preconnected
          (SimpleGraph.induce_pair_connected_of_adj e).preconnected ⟨x,hx,Or.inl rfl⟩
      have inc : S ∪ {x,y} ⊆ core G k := union_subset sub
        (insert_subset (sub hx) (singleton_subset_iff.mpr yc))
      have h := eq _ subset_union_left joined inc
      exact mem_filter.mpr ⟨by rw [h]; simp,e⟩
    exact (core_count (sub hx)).trans ((card_le_card keep).trans (Nat.le_add_left ..))
  · rintro ⟨S,u,p⟩
    exact p.2.1.subset u

end FrontierDepth
