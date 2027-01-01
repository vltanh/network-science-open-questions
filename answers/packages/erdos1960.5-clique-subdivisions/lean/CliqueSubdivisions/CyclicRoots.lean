module

public import CliqueSubdivisions.CyclicBase
public import CliqueSubdivisions.ForestExterior

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest Simplicity

variable {n : ℕ} {C A : Finset (Fin n)} {S : EdgeSet n} {v : Fin n}

/-- The vertices in A sit in trees attached to the root set C.
All incidences of these vertices stay inside the selected trees. -/
structure Rooted (C A : Finset (Fin n)) (S : EdgeSet n) : Prop where
  disj : Disjoint C A
  outer : ∀ x ∈ A, x ∉ core (host S)
  closed : ∀ x ∈ A, ∀ y, (host S).Adj x y → y ∈ C ∪ A
  reach : ∀ x ∈ A, ∃ u ∈ C, u ∈ cluster S x
  unique : ∀ x ∈ A, ∀ u ∈ C, u ∈ cluster S x → ∀ y ∈ C, y ∈ cluster S x → u = y

lemma cyc_closed (hv : v ∈ cyc S) {y : Fin n} (ha : (host S).Adj v y) : y ∈ cyc S := by
  obtain ⟨u,hu,hr⟩ := mem_cyc.mp hv
  exact mem_cyc.mpr ⟨u,hu,ha.symm.reachable.trans hr⟩

lemma cyc_rooted (S : EdgeSet n) : Rooted (verts S) (cyc S \ verts S) S := by
  refine ⟨disjoint_left.mpr (fun x hx ha => (mem_sdiff.mp ha).2 hx),
    fun _ hx => (mem_sdiff.mp hx).2,?_,?_,?_⟩
  · intro x hx y ha
    by_cases hy : y ∈ verts S
    · exact mem_union_left _ hy
    exact mem_union_right _ (mem_sdiff.mpr ⟨cyc_closed (mem_sdiff.mp hx).1 ha,hy⟩)
  · intro x hx
    exact (cyc_iff S x).mp (mem_sdiff.mp hx).1
  intro x hx u hu hc y hy hc'
  exact uniq_core S x u (mem_inter.mpr ⟨hc,hu⟩) y (mem_inter.mpr ⟨hc',hy⟩)

lemma cluster_root (S : EdgeSet n) (v : Fin n) :
    ∃ u ∈ cluster S v, Rooted {u} ((cluster S v).erase u) S := by
  have h : ∃ u ∈ cluster S v, ∀ x ∈ cluster S v, x ∈ core (host S) → x = u := by
    by_cases hv : v ∈ cyc S
    · obtain ⟨u,hu,hc⟩ := (cyc_iff S v).mp hv
      exact ⟨u,hc,fun x hx hh => uniq_core S v x (mem_inter.mpr ⟨hx,hh⟩)
        u (mem_inter.mpr ⟨hc,hu⟩)⟩
    exact ⟨v,self_cluster S v,fun x hx hh => (hv ((cyc_iff S v).mpr ⟨x,hh,hx⟩)).elim⟩
  obtain ⟨u,hu,hh⟩ := h
  have he (x) (hx : x ∈ (cluster S v).erase u) : x ∉ core (host S) :=
    fun h => (mem_erase.mp hx).1 (hh x (mem_erase.mp hx).2 h)
  refine ⟨u,hu,by simp,he,?_,?_,?_⟩
  · intro x hx y ha
    rw [singleton_union,insert_erase hu]
    exact mem_cluster.mpr ((mem_cluster.mp (mem_erase.mp hx).2).trans
      (outside_adj ha (he _ hx)).reachable)
  · intro x hx
    exact ⟨u,mem_singleton_self _,by rw [cluster_eq (mem_erase.mp hx).2];exact hu⟩
  intro x hx i hi _ j hj _
  exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm

private lemma orient {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {u v x y : Fin n}
    (p : G.Walk u x) (q : G.Walk v y) (hp : p.IsPath) (hq : q.IsPath)
    (he : u = v) (ha : G.Adj x y) :
    (p.penultimate = y ∧ q.penultimate ≠ x) ∨ (q.penultimate = x ∧ p.penultimate ≠ y) := by
  subst v
  by_cases hy : y ∈ p.support
  · have hn := hG.ne_mem_support_of_support_of_adj_of_isPath hp hq ha hy
    refine Or.inl ⟨(hG.eq_penultimate_of_adj_end hp ha hy).symm,fun h => hn ?_⟩
    rw [← h]
    exact q.getVert_mem_support _
  have hx := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp ha.symm hy
  refine Or.inr ⟨(hG.eq_penultimate_of_adj_end hq ha.symm hx).symm,fun h => hy ?_⟩
  rw [← h]
  exact p.getVert_mem_support _

/-- Every edge meeting A has exactly one end whose parent is the other end. -/
structure Points (A C : Finset (Fin n)) (S : EdgeSet n) (f : ↥A → ↥(C ∪ A)) : Prop where
  adj : ∀ x, (host S).Adj x.val (f x).val
  anti : ∀ x y, (f x).val = y.val → (f y).val ≠ x.val
  all : ∀ x, ∀ y, (host S).Adj x.val y →
    (f x).val = y ∨ ∃ z : ↥A, z.val = y ∧ (f z).val = x.val

lemma Rooted.points (h : Rooted C A S) : ∃ f : ↥A → ↥(C ∪ A), Points A C S f := by
  let G := host (outside (verts S) S)
  have hg : G.IsAcyclic := outside_acyclic S
  choose r hr hc using fun x : ↥A => h.reach x.val x.property
  choose p hp using fun x : ↥A => (mem_cluster.mp (hc x)).symm.exists_isPath
  have ha (x : ↥A) : G.Adj x.val (p x).penultimate := by
    have hn : r x ≠ x.val := disjoint_iff_ne.mp h.disj _ (hr x) _ x.property
    exact ((p x).adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hn)).symm
  have ha' (x : ↥A) := outside_le S (ha x)
  let f (x : ↥A) : ↥(C ∪ A) := ⟨(p x).penultimate,h.closed _ x.property _ (ha' x)⟩
  have he (x y : ↥A) (hxy : (host S).Adj x.val y.val) :
      ((f x).val = y.val ∧ (f y).val ≠ x.val) ∨
        ((f y).val = x.val ∧ (f x).val ≠ y.val) := by
    have hd := outside_adj hxy (h.outer _ x.property)
    have hy : y.val ∈ cluster S x.val := mem_cluster.mpr hd.reachable
    have he' := h.unique _ x.property _ (hr x) (hc x) _ (hr y)
      ((cluster_eq hy) ▸ (hc y))
    exact orient hg (p x) (p y) (hp x) (hp y) he' hd
  refine ⟨f,⟨ha',?_,?_⟩⟩
  · intro x y hxy
    have h' : (host S).Adj x.val y.val := hxy ▸ (show (host S).Adj x.val (f x).val from ha' x)
    exact ((he x y h').resolve_right (fun h => h.2 hxy)).2
  intro x y hxy
  by_cases hy : y ∈ A
  · rcases he x ⟨y,hy⟩ hxy with h' | h'
    · exact Or.inl h'.1
    exact Or.inr ⟨⟨y,hy⟩,rfl,h'.1⟩
  have hy' := (mem_union.mp (h.closed _ x.property _ hxy)).resolve_right hy
  have hd := outside_adj hxy (h.outer _ x.property)
  have hr' := h.unique _ x.property _ (hr x) (hc x) _ hy' (mem_cluster.mpr hd.reachable)
  have hs : y ∈ (p x).support := hr' ▸ (p x).start_mem_support
  exact Or.inl (hg.eq_penultimate_of_adj_end (hp x) hd hs).symm

/-- Edges encoded by a choice of parent for each nonroot. -/
def links (A C : Finset (Fin n)) (f : ↥A → ↥(C ∪ A)) : EdgeSet n :=
  univ.filter fun e => ∃ x, ends e = {x.val,(f x).val}

variable {f : ↥A → ↥(C ∪ A)}

lemma Points.code (h : Points A C S f) : outside Aᶜ S = links A C f := by
  have he (x : ↥A) (y : Fin n) (e : Label n) (hm : (host S).Adj x.val y)
      (hh : ends e = {x.val,y}) : e ∈ links A C f := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases h.all x y hm with h' | ⟨z,hz,hz'⟩
    · exact ⟨x,by rw [hh,h']⟩
    exact ⟨z,by rw [hh,hz,hz',pair_comm]⟩
  ext e
  constructor
  · intro hh
    obtain ⟨hm,hn⟩ := mem_filter.mp hh
    obtain ⟨x,y,hxy,hc⟩ := card_eq_two.mp (ends_card e)
    by_cases hx : x ∈ A
    · exact he ⟨x,hx⟩ y e ⟨hxy,e,hm,hc⟩ hc
    have hy : y ∈ A := by
      by_contra hy
      apply hn
      rw [hc]
      exact insert_subset (mem_compl.mpr hx) (singleton_subset_iff.mpr (mem_compl.mpr hy))
    have he' := hc.trans (pair_comm x y)
    exact he ⟨y,hy⟩ x e ⟨hxy.symm,e,hm,he'⟩ he'
  intro hh
  obtain ⟨x,hx⟩ := (mem_filter.mp hh).2
  obtain ⟨_,e',he',h'⟩ := h.adj x
  refine mem_filter.mpr ⟨(ends_inj n (hx.trans h'.symm)).symm ▸ he',fun hi => ?_⟩
  exact mem_compl.mp (hi (show x.val ∈ ends e by rw [hx];simp)) x.property

lemma Points.card (h : Points A C S f) : (links A C f).card = A.card := by
  choose e he hei using fun x : ↥A => (h.adj x).2
  rw [← Fintype.card_coe A,← card_univ]
  symm
  apply card_bij (fun x _ => e x)
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,x,hei x⟩
  · intro x _ y _ hh
    rcases pair_cases (h.adj x).ne ((hei x).symm.trans (hh ▸ hei y)) with ht|ht
    · exact Subtype.ext ht.1
    exact (h.anti x y ht.2 ht.1.symm).elim
  intro d hd
  obtain ⟨x,hx⟩ := (mem_filter.mp hd).2
  exact ⟨x,mem_univ _,ends_inj _ ((hei x).trans hx.symm)⟩

end

end CliqueSubdivisions.Cyclic
