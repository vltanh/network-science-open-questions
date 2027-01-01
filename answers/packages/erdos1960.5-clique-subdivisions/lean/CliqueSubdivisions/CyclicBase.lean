module

public import CliqueSubdivisions.CyclicDefs
public import CliqueSubdivisions.SimplicityCore
public import CliqueSubdivisions.Orthants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {n : ℕ} {S : EdgeSet n} {u v x : Fin n}

lemma mem_cyc :
    v ∈ cyc S ↔ ∃ u ∈ core (host S), (host S).Reachable v u := by simp [cyc]

lemma mem_cluster :
    x ∈ cluster S v ↔ (host (outside (verts S) S)).Reachable v x := by
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma core_sub (S : EdgeSet n) : core (host S) ⊆ cyc S :=
  fun u hu => mem_cyc.mpr ⟨u,hu,.rfl⟩

lemma cyc_mono {T : EdgeSet n} (h : S ⊆ T) : cyc S ⊆ cyc T := by
  intro v hv
  obtain ⟨u,hu,hr⟩ := mem_cyc.mp hv
  exact mem_cyc.mpr ⟨u,core_mono (host_mono h) hu,hr.mono (host_mono h)⟩

lemma self_cluster (S : EdgeSet n) (v : Fin n) : v ∈ cluster S v := mem_cluster.mpr .rfl

lemma cluster_eq (h : x ∈ cluster S v) : cluster S x = cluster S v := by
  ext u
  rw [mem_cluster,mem_cluster]
  exact ⟨(mem_cluster.mp h).trans,(mem_cluster.mp h).symm.trans⟩

lemma outside_le (S : EdgeSet n) : host (outside (verts S) S) ≤ host S :=
  host_mono (filter_subset _ _)

lemma outside_adj (h : (host S).Adj v x) (hv : v ∉ core (host S)) :
    (host (outside (verts S) S)).Adj v x := by
  obtain ⟨hn,e,he,he'⟩ := h
  refine ⟨hn,e,mem_filter.mpr ⟨he,?_⟩,he'⟩
  exact fun h => hv (h (by change v ∈ (edgeLabels n e).val;rw [he'];simp))

lemma outside_root (h : (host (outside (verts S) S)).Adj u v)
    (hu : u ∈ core (host S)) : v ∉ core (host S) := by
  obtain ⟨_,e,he,he'⟩ := h
  intro hv
  apply (mem_filter.mp he).2
  change ends e = {u,v} at he'
  rw [he']
  exact insert_subset hu (singleton_subset_iff.mpr hv)

lemma cyc_iff (S : EdgeSet n) (v : Fin n) :
    v ∈ cyc S ↔ ∃ u ∈ core (host S), u ∈ cluster S v := by
  rw [mem_cyc]
  constructor
  · rintro ⟨u,hu,hr⟩
    have he := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hr.symm
    clear hr
    induction he with
    | refl => exact ⟨u,hu,self_cluster S u⟩
    | @tail v x _ ha ih =>
      by_cases hx : x ∈ core (host S)
      · exact ⟨x,hx,self_cluster S x⟩
      obtain ⟨y,hy,hv⟩ := ih
      exact ⟨y,hy,mem_cluster.mpr ((outside_adj ha.symm hx).reachable.trans (mem_cluster.mp hv))⟩
  rintro ⟨u,hu,hh⟩
  exact ⟨u,hu,(mem_cluster.mp hh).mono (outside_le S)⟩

lemma support_subset {G : SimpleGraph (Fin n)} (hG : G ≤ host S) (p : G.Walk u v)
    (h : ∀ x ∈ p.support, x ∉ core (host S) → (p.toSubgraph.neighborSet x).ncard = 2) :
    p.support.toFinset ⊆ core (host S) := by
  refine subset_union_right.trans (subset_core (S := core (host S) ∪ p.support.toFinset) ?_)
  intro x hx
  by_cases hc : x ∈ core (host S)
  · exact (core_thick _ x hc).trans (card_le_card (nbr_mono le_rfl subset_union_left _))
  have hp := List.mem_toFinset.mp ((mem_union.mp hx).resolve_left hc)
  rw [← h x hp hc,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro y hy
  change p.toSubgraph.Adj x y at hy
  exact mem_filter.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr
    ((p.mem_verts_toSubgraph).mp hy.snd_mem)),hG (p.toSubgraph.adj_sub hy)⟩

lemma uniq_core (S : EdgeSet n) (v : Fin n) :
    ∀ u ∈ cluster S v ∩ core (host S), ∀ x ∈ cluster S v ∩ core (host S), u = x := by
  intro u hu x hx
  obtain ⟨hu,hu'⟩ := mem_inter.mp hu
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨p,hp⟩ := ((mem_cluster.mp hu).symm.trans (mem_cluster.mp hx)).exists_isPath
  have h : p.support.toFinset ⊆ core (host S) := by
    apply support_subset (outside_le S)
    intro y hy hc
    obtain ⟨i,rfl,hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
    have hn : i ≠ 0 := fun e => hc (by rw [e,p.getVert_zero]; exact hu')
    have hl : i ≠ p.length := fun e => hc (by rw [e,p.getVert_length]; exact hx')
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hn (lt_of_le_of_ne hi hl)
  by_contra hne
  have ha := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  exact outside_root ha hu' (h (List.mem_toFinset.mpr (p.getVert_mem_support 1)))

lemma outside_acyclic (S : EdgeSet n) :
    (host (outside (verts S) S)).IsAcyclic := by
  intro u p hp
  have h : p.support.toFinset ⊆ core (host S) := support_subset (outside_le S) p
    (fun _ hx _ => hp.ncard_neighborSet_toSubgraph_eq_two hx)
  exact outside_root (p.adj_snd hp.not_nil)
    (h (List.mem_toFinset.mpr p.start_mem_support))
    (h (List.mem_toFinset.mpr (p.getVert_mem_support 1)))

end

end CliqueSubdivisions.Cyclic
