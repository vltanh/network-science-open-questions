module

public import MayerRatios.NbcWeights

@[expose] public section

namespace MayerRatios.Front.Attachment

open Finset Nbc
open scoped Classical
noncomputable section

variable {V : Type}

/-- Free edges and edges incident to the new vertex have disjoint labels. -/
def free (V : Type) : Sym2 V ↪ Sym2 (Option V) :=
  (⟨some,Option.some_injective V⟩ : V ↪ Option V).sym2Map

lemma free_edge (u v : V) : free V s(u,v) = s(some u,some v) := rfl

def spoke (V : Type) : V ↪ Sym2 (Option V) where
  toFun v := s(some v,none)
  inj' := by
    intro u v he
    simpa [Sym2.eq_iff] using he

lemma separate (e : Sym2 V) (u : V) : free V e ≠ spoke V u := by
  induction e using Sym2.ind with
  | _ v w => simp [free_edge,spoke]

lemma disjoint (F : Finset (Sym2 V)) (S : Finset V) :
    Disjoint (F.map (free V)) (S.map (spoke V)) := by
  refine disjoint_left.mpr fun e he hs => ?_
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  obtain ⟨u,_,hu⟩ := mem_map.mp hs
  exact separate a u hu.symm

/-- The host with free edges F and neighbours S of the new vertex. -/
def enlarge (F : Finset (Sym2 V)) (S : Finset V) :=
  F.map (free V) ∪ S.map (spoke V)

variable {F G : Finset (Sym2 V)} {S T : Finset V} {u v : V}

lemma free_mem {e : Sym2 V} : free V e ∈ enlarge F S ↔ e ∈ F := by
  rw [enlarge,mem_union,mem_map']
  exact or_iff_left (fun h => by
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    exact separate e j hj.symm)

lemma spoke_mem : spoke V u ∈ enlarge F S ↔ u ∈ S := by
  rw [enlarge,mem_union,mem_map']
  exact or_iff_right (fun h => by
    obtain ⟨e,_,he⟩ := mem_map.mp h
    exact separate e u he)

lemma free_iff : s(some u,some v) ∈ enlarge F S ↔ s(u,v) ∈ F :=
  free_mem (e := s(u,v)) (S := S)

lemma spoke_iff : s(some u,none) ∈ enlarge F S ↔ u ∈ S := spoke_mem

lemma root_iff : s(none,some u) ∈ enlarge F S ↔ u ∈ S := by
  rw [Sym2.eq_swap,spoke_iff]

lemma no_loop : s(none,none) ∉ enlarge F S := by
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨e,_,he⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ a b => simp [free_edge] at he
  obtain ⟨v,_,hv⟩ := mem_map.mp h
  simp [spoke] at hv

lemma enlarge_inj (h : enlarge F S = enlarge G T) : F = G ∧ S = T := by
  constructor
  · ext e
    rw [← free_mem (S := S),h,free_mem]
  ext j
  rw [← spoke_mem (F := F),h,spoke_mem]

lemma enlarge_mono (h : F ⊆ G) (k : S ⊆ T) : enlarge F S ⊆ enlarge G T :=
  union_subset_union (map_subset_map.mpr h) (map_subset_map.mpr k)

lemma enlarge_diff (F G : Finset (Sym2 V)) (S T : Finset V) :
    enlarge F S \ enlarge G T = enlarge (F \ G) (S \ T) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;>
      simp only [mem_sdiff,free_iff,spoke_iff,root_iff,no_loop,false_and]

lemma enlarge_all (V : Type) [Fintype V] :
    allEdges (Option V) = enlarge (allEdges V) univ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;>
      simp [allEdges_mem,free_iff,spoke_iff,root_iff,no_loop]

end
end MayerRatios.Front.Attachment
