module

public import CliqueSubdivisions.BranchGraph
public import CliqueSubdivisions.FarBase
public import CliqueSubdivisions.Separation

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Simplicity Pivot Separation

variable {n m B J : ℕ} {S : EdgeSet n} {A : Finset (Fin n)}
    {v : Word A.card m} {π : Shuffle m}

/-- Adjoining a simple path between core vertices preserves minimum degree two. -/
lemma route_core {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hx : x ∈ core G) (hy : y ∈ core G) (p : Route G x y J) :
    ∀ t ≤ p.len, p.atStep t ∈ core G := by
  let U := core G ∪ (Iic p.len).image p.atStep
  have hm (t) (ht : t ≤ p.len) : p.atStep t ∈ U :=
    mem_union_right _ (mem_image_of_mem _ (mem_Iic.mpr ht))
  have h : Thick G U := by
    intro u hu
    by_cases hc : u ∈ core G
    · exact (core_thick G _ hc).trans (card_le_card (nbr_mono le_rfl subset_union_left _))
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ((mem_union.mp hu).resolve_left hc)
    have h₀ : 0 < t := Nat.pos_of_ne_zero fun he => hc (by rw [he,p.start];exact hx)
    have h₁ : t < p.len := (mem_Iic.mp ht).lt_of_ne fun he => hc (by rw [he,p.finish];exact hy)
    have hprev := (p.adj (t-1) (by omega)).symm
    rw [Nat.sub_add_cancel h₀] at hprev
    refine one_lt_card_iff.mpr ⟨p.atStep (t-1),p.atStep (t+1),?_,?_,?_⟩
    · exact mem_filter.mpr ⟨hm _ (by omega),hprev⟩
    · exact mem_filter.mpr ⟨hm _ h₁,p.adj t h₁⟩
    exact p.inj (t-1) (t+1) (by omega) h₁ |>.mt (by omega)
  exact fun t ht => subset_core h (hm t ht)

lemma short_of_route (ha : verts S = A) (hr : Realizes A (within A S) (v ∘ π.symm))
    {x y : Fin A.card} (p : Route (host S) (name A x) (name A y) J) :
    short v π x y J := by
  have hsub : A ⊆ core (host S) := le_of_eq ha.symm
  have hc := route_core (hsub (name_mem A x)) (hsub (name_mem A y)) p
  have lift (t : ℕ) : ∃ u : Fin A.card, t ≤ p.len → name A u = p.atStep t := by
    by_cases ht : t ≤ p.len
    · obtain ⟨u,hu⟩ := name_surj (A := A) ((show core (host S) ⊆ A from le_of_eq ha) (hc t ht))
      exact ⟨u,fun _ => hu⟩
    exact ⟨x,fun h => (ht h).elim⟩
  choose q hq using lift
  refine ⟨p.len,p.pos,p.bound,q,name_inj A ((hq _ (Nat.zero_le _)).trans p.start),
    name_inj A ((hq _ le_rfl).trans p.finish),?_,?_⟩
  · intro i hi j hj he
    exact p.inj i j hi hj ((hq i hi).symm.trans ((congrArg (name A) he).trans (hq j hj)))
  intro t ht
  have he : (host S).Adj (name A (q t)) (name A (q (t+1))) := by
    rw [hq _ ht.le,hq _ ht]
    exact p.adj t ht
  exact ((word_adj hr _ _).mpr he).2

lemma core_degree (ha : verts S = A) (hr : Realizes A (within A S) (v ∘ π.symm))
    (x : Fin A.card) : freq v x = (nbr (host S) (core (host S)) (name A x)).card := by
  rw [← show freq (v ∘ π.symm) x = freq v x from Arms.freq_change π v x,
    realized_degree hr,internal_neighbors _ _ (name_mem A x)]
  exact congrArg card (congrArg (fun U => nbr (host S) U (name A x)) ha.symm)

lemma close_pair {T : Finset (Fin A.card)}
    (ht : ∀ d, (heavy v d).card ≤ B → heavy v d ⊆ T)
    (ha : verts S = A) (hr : Realizes A (within A S) (v ∘ π.symm))
    (hw : Eligible (v ∘ π.symm)) (hc : close B J S) :
    ∃ q ∈ T ×ˢ T, q.1 ≠ q.2 ∧ short v π q.1 q.2 J := by
  obtain ⟨d,_,hd,x,y,hx,hy,hne,h₁,h₂,⟨p⟩⟩ := hc
  have hsub : core (host S) ⊆ A := le_of_eq ha
  obtain ⟨u,rfl⟩ := name_surj (hsub hx)
  obtain ⟨w,rfl⟩ := name_surj (hsub hy)
  rw [(records_of_shuffle ha hr hw).supply_eq] at hd
  refine ⟨(u,w),mem_product.mpr ⟨ht d hd ?_,ht d hd ?_⟩,
    fun he => hne (congrArg _ he),short_of_route ha hr p⟩
  · exact mem_filter.mpr ⟨mem_univ _,h₁.trans_eq (core_degree ha hr _).symm⟩
  exact mem_filter.mpr ⟨mem_univ _,h₂.trans_eq (core_degree ha hr _).symm⟩

end

end CliqueSubdivisions.Bare.Branch
