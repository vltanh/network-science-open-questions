module

public import CliqueSubdivisions.ContactBlock

@[expose] public section

namespace CliqueSubdivisions.Contact

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Cyclic Simplicity

variable {n D : ℕ} {S : EdgeSet n} {A : Finset (Fin n)} {x v : Fin n}

/-- Contacts connected to the core and all simple paths joining them to it. -/
def paths (S : EdgeSet n) (A : Finset (Fin n)) :=
  univ.filter fun x => x ∈ core (host S) ∨
    ∃ i ∈ A, ∃ r ∈ core (host S), ∃ p : (host S).Walk i r, p.IsPath ∧ x ∈ p.support

def witness (S : EdgeSet n) (A : Finset (Fin n)) :=
  insert (Fin.last n) ((paths S A).image Fin.castSucc)

lemma paths_witness (S : EdgeSet n) (A : Finset (Fin n)) :
    ∀ x ∈ paths S A, x.castSucc ∈ witness S A :=
  fun _ hx => mem_insert_of_mem (mem_image_of_mem _ hx)

lemma core_paths (S : EdgeSet n) (A : Finset (Fin n)) : core (host S) ⊆ paths S A :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,Or.inl hx⟩

lemma cyclic_paths (S : EdgeSet n) (A : Finset (Fin n)) : A ∩ cyc S ⊆ paths S A := by
  intro i hi
  obtain ⟨ha,hc⟩ := mem_inter.mp hi
  obtain ⟨r,hr,he⟩ := mem_cyc.mp hc
  obtain ⟨p,hp⟩ := he.exists_isPath
  exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,ha,r,hr,p,hp,p.start_mem_support⟩⟩

lemma contact_edges (S : EdgeSet n) (A : Finset (Fin n)) :
    (A ∩ cyc S).card ≤ (nbr (host (attachVertex S A)) (witness S A) (Fin.last n)).card := by
  rw [← card_image_of_injective _ (Fin.castSucc_injective n)]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨paths_witness S A i (cyclic_paths S A hi),
    (attach_last S A i).mpr (mem_inter.mp hi).1⟩

private lemma old_degree (hx : x ∈ paths S A) :
    2 ≤ (nbr (host (attachVertex S A)) (witness S A) x.castSucc).card := by
  have h := nbr_map (Fin.castSucc_injective n)
    (fun i j => (attach_old S A i j).mpr) (paths_witness S A) x
  by_cases hc : x ∈ core (host S)
  · exact (core_thick _ _ hc).trans ((card_le_card (nbr_mono le_rfl (core_paths S A) _)).trans h)
  obtain ⟨i,hi,r,hr,p,hp,hx'⟩ := (mem_filter.mp hx).2.resolve_left hc
  have hs (y : Fin n) (hy : y ∈ p.support) : y ∈ paths S A :=
    mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,hi,r,hr,p,hp,hy⟩⟩
  by_cases he : x = i
  · subst x
    have ha := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne (fun e => hc (e.symm ▸ hr)))
    rw [← card_pair (Fin.castSucc_ne_last p.snd).symm]
    apply card_le_card
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_filter.mpr ⟨mem_insert_self _ _,((attach_last S A i).mpr hi).symm⟩
    · exact mem_filter.mpr ⟨paths_witness S A p.snd (hs _ (p.getVert_mem_support 1)),
        (attach_old S A i _).mpr ha⟩
  apply le_trans _ h
  obtain ⟨j,rfl,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx'
  have hn : j ≠ 0 := fun e => he (by rw [e,p.getVert_zero])
  have hl : j ≠ p.length := fun e => hc (by rw [e,p.getVert_length];exact hr)
  rw [← hp.ncard_neighborSet_toSubgraph_internal_eq_two hn (lt_of_le_of_ne hj hl),
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro y hy
  change p.toSubgraph.Adj (p.getVert j) y at hy
  exact mem_filter.mpr ⟨hs y ((p.mem_verts_toSubgraph).mp hy.snd_mem),p.toSubgraph.adj_sub hy⟩

lemma witness_thick (h : 2 ≤ (A ∩ cyc S).card) :
    Thick (host (attachVertex S A)) (witness S A) := by
  intro y hy
  rcases mem_insert.mp hy with rfl|hx
  · exact h.trans (contact_edges S A)
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  exact old_degree hx'

lemma last_lower (h : 2 ≤ (A ∩ cyc S).card) (hd : D ≤ (A ∩ cyc S).card) :
    Fin.last n ∈ qualified (host (attachVertex S A)) D := by
  have hs := subset_core (witness_thick h)
  exact mem_filter.mpr ⟨hs (mem_insert_self _ _),
    hd.trans ((contact_edges S A).trans (card_le_card (nbr_mono le_rfl hs _)))⟩

end

end CliqueSubdivisions.Contact
