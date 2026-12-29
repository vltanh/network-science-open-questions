module

public import LateClique.Run

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d : ℕ} {U : Finset V} {G J : Graph V} {x y : V}

variable {u v : V}

private def unlink (G : Graph V) (u v : V) : Graph V :=
  fun x y => G x y ∧ ¬(x = u ∧ y = v) ∧ ¬(x = v ∧ y = u)

private lemma delete_valid (hg : Valid d U G) (u v : V) : Valid d U (unlink G u v) := by
  refine ⟨⟨fun x h => hg.simple.1 x h.1,?_⟩,fun x y h => hg.inside _ _ h.1,?_⟩
  · rintro x y ⟨h,h1,h2⟩
    exact ⟨hg.simple.2 x y h,fun hc => h2 hc.symm,fun hc => h1 hc.symm⟩
  · intro x
    exact (deg_mono (fun _ _ h => h.1) x).trans (hg.bound _)

omit [Fintype V] in
private lemma relink (hg : Simple G) (huv : G u v) : link (unlink G u v) u v = G := by
  funext a b
  apply propext
  constructor
  · rintro (hh|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hh.1
    · exact huv
    · exact hg.2 _ _ huv
  · intro hab
    by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · exact Or.inr h
    exact Or.inl ⟨hab,not_or.mp h⟩

private lemma switch (hg : Valid d U G) (hj : Valid d U J)
    (hsub : ∀ a b, G a b → J a b)
    (hx : x ∈ active d U J) (hy : y ∈ active d U J)
    (hrep : x = y → deg J y + 2 ≤ d)
    (huv : J u v) (hextra : ¬ G u v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hnx : ¬ J x u) (hny : ¬ J y v) :
    ∃ K : Graph V, Valid d U K ∧ (∀ a b, G a b → K a b) ∧
      deficit d U K + 2 = deficit d U J := by
  let L := unlink J u v
  have hl : Valid d U L := delete_valid hj _ _
  have huv' : u ≠ v := fun h => hj.simple.1 v (h ▸ huv)
  have h0 : ¬ L u v := fun h => h.2.1 ⟨rfl,rfl⟩
  have h1 : ¬ L v u := fun h => h.2.2 ⟨rfl,rfl⟩
  have hr : link L u v = J := relink hj.simple huv
  have hu : deg L u + 1 = deg J u := (deg_link huv' h0).symm.trans (by rw [hr])
  have hv : deg L v + 1 = deg J v := (deg_link huv'.symm h1).symm.trans (by rw [link_comm,hr])
  have hh : (u,v) ∈ options d U L := mem_options.mpr
    ⟨⟨hj.inside _ _ huv,hu.le.trans (hj.bound _)⟩,⟨hj.right huv,hv.le.trans (hj.bound _)⟩,huv',h0⟩
  have hdx : deg L x = deg J x := (deg_link_other L hxu hxv).symm.trans (by rw [hr])
  have hdy : deg L y = deg J y := (deg_link_other L hyu hyv).symm.trans (by rw [hr])
  have hx1 := mem_active.mp hx
  have hy1 := mem_active.mp hy
  have hx2 : (x,u) ∈ options d U L := mem_options.mpr
    ⟨⟨hx1.1,hdx.trans_lt hx1.2⟩,(mem_options.mp hh).1,hxu,fun h => hnx h.1⟩
  have hl' := hl.link hx2
  have hdy' : deg (link L x u) y < d := by
    by_cases hxy : x = y
    · subst x
      rw [deg_link hyu (show ¬ L y u from fun h => hnx h.1), hdy]
      exact hrep rfl
    rw [deg_link_other _ (Ne.symm hxy) hyu,hdy]
    exact hy1.2
  have hdv : deg (link L x u) v < d := by
    rw [deg_link_other _ hxv.symm huv'.symm]
    exact hv.le.trans (hj.bound _)
  have hny' : ¬ link L x u y v := by
    rintro (h|h|h)
    · exact hny h.1
    · exact huv' h.2.symm
    · exact hyu h.1
  have hy2 : (y,v) ∈ options d U (link L x u) :=
    mem_options.mpr ⟨⟨hy1.1,hdy'⟩,⟨hj.right huv,hdv⟩,hyv,hny'⟩
  refine ⟨_,hl'.link hy2,?_,?_⟩
  · intro a b he
    refine Or.inl (Or.inl ⟨hsub _ _ he,?_,?_⟩)
    · rintro ⟨rfl,rfl⟩
      exact hextra he
    · rintro ⟨rfl,rfl⟩
      exact hextra (hg.simple.2 _ _ he)
  · have h := deficit_link hl.simple hh
    rw [hr] at h
    have := deficit_link hl.simple hx2
    have := deficit_link hl'.simple hy2
    omega

private def closed (G : Graph V) (v : V) := insert v (neighbors G v)

private lemma closed_size (h : Valid d U G) (v : V) : #(closed G v) ≤ d+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (h.bound v) _)

private lemma untouched_edge (hj : Valid d U J)
    (hbound : #(active d U J) ≤ d)
    (ht : 4*(d+1)^3 ≤ deficit d U G) (x y : V) :
    ∃ u v, J u v ∧ ¬ G u v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ¬ J x u ∧ ¬ J y v := by
  let B := closed J x ∪ closed J y
  let Z := active d U J ∪ B.biUnion (closed J)
  have hb : #B ≤ 2*(d+1) := by
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (closed_size hj x) (closed_size hj y))
    unfold B
    omega
  have hz : #Z ≤ d + (2*(d+1))*(d+1) := by
    apply (card_union_le _ _).trans
    refine Nat.add_le_add hbound (card_biUnion_le.trans ?_)
    have h := sum_le_sum (s := B) (fun z _ => closed_size hj z)
    simp only [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hb)
  have ha : #Z < #(active d U G) := by
    by_contra! hq
    have h1 := ht.trans ((active_bounds d U G).2.trans (Nat.mul_le_mul_left d (hq.trans hz)))
    nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)]
  obtain ⟨u,hu,hzu⟩ := exists_mem_notMem_of_card_lt_card ha
  have hnu : u ∉ active d U J := fun h => hzu (mem_union_left _ h)
  have hclose (z : V) (hz : z ∈ B) : u ∉ closed J z := fun h =>
    hzu (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,h⟩))
  have huv : u ∉ B := fun h => hclose u h (mem_insert_self _ _)
  have hju : d ≤ deg J u :=
    le_of_not_gt fun h => hnu (mem_active.mpr ⟨(mem_active.mp hu).1,h⟩)
  have hsg : deg G u < deg J u := (mem_active.mp hu).2.trans_le hju
  obtain ⟨v,hv,hgv⟩ := exists_mem_notMem_of_card_lt_card
    (show #(neighbors G u) < #(neighbors J u) from hsg)
  have huv' := mem_neighbors.mp hv
  have hvb : v ∉ B := fun h => hclose v h
    (mem_insert_of_mem (mem_neighbors.mpr (hj.simple.2 u v huv')))
  simp only [B,closed,mem_union,mem_insert,mem_neighbors,not_or] at huv hvb
  exact ⟨u,v,huv',fun h => hgv (mem_neighbors.mpr h),Ne.symm huv.1.1,Ne.symm hvb.1.1,
    Ne.symm huv.2.1,Ne.symm hvb.2.1,huv.1.2,hvb.2.2⟩

private lemma active_pair (hdef : 2 ≤ deficit d U G) :
    ∃ x y, x ∈ active d U G ∧ y ∈ active d U G ∧ (x = y → deg G y + 2 ≤ d) := by
  have ha : (active d U G).Nonempty := by
    by_contra! h
    rw [active_sum, h, sum_empty] at hdef
    omega
  obtain ⟨x,hx⟩ := ha
  by_cases h : ∃ y ∈ active d U G, x ≠ y
  · obtain ⟨y,hy,hxy⟩ := h
    exact ⟨x,y,hx,hy,fun he => (hxy he).elim⟩
  push Not at h
  have h' : active d U G = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨hx,fun y hy => (h y hy).symm⟩
  rw [active_sum,h',sum_singleton] at hdef
  exact ⟨x,x,hx,hx,fun _ => by omega⟩

/-- A partial graph with large even deficit admits a regular completion. See `lem:completion`. -/
theorem completion (V : Type) [Fintype V] (d : ℕ) (U : Finset V) (G : Graph V)
    (hd : 1 ≤ d) (hg : Valid d U G) (he : Even (deficit d U G))
    (ht : 4 * (d+1)^3 ≤ deficit d U G) :
    ∃ J : Graph V, prepared d U J ∧ ∀ x y, G x y → J x y := by
  let P (j : ℕ) := ∃ J : Graph V, Valid d U J ∧ (∀ v w, G v w → J v w) ∧
    deficit d U J = 2*j
  have hex : ∃ j, P j := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,G,hg,fun _ _ h => h,by omega⟩
  let j := Nat.find hex
  obtain ⟨J,hj,hsub,hdef⟩ := show P j from Nat.find_spec hex
  by_cases h0 : j = 0
  · exact ⟨J,⟨hj,by omega⟩,hsub⟩
  have hmin (K : Graph V) (hk : Valid d U K) (hsub' : ∀ v w, G v w → K v w)
      (hk' : deficit d U K + 2 = deficit d U J) : False := by
    have hle : j ≤ j-1 := Nat.find_min' hex ⟨K,hk,hsub',by omega⟩
    omega
  have hf : options d U J = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ hab
    exact hmin _ (hj.link hab) (fun v w h => Or.inl (hsub v w h)) (deficit_link hj.simple hab)
  have hbound : #(active d U J) ≤ d := by
    have h := card_options_lower d U J
    rw [hf,card_empty,zero_add,sq] at h
    rcases Nat.eq_zero_or_pos #(active d U J) with hz | hz
    · omega
    exact Nat.le_of_mul_le_mul_left h hz
  obtain ⟨x,y,hx,hy,hrep⟩ := active_pair (G := J) (U := U) (d := d) (by omega)
  obtain ⟨u,v,huv,hgv,hxu,hxv,hyu,hyv,hnx,hny⟩ := untouched_edge hj hbound ht x y
  obtain ⟨K,hk,hsub',hk'⟩ :=
    switch hg hj hsub hx hy hrep huv hgv hxu hxv hyu hyv hnx hny
  exact (hmin K hk hsub' hk').elim

end LateClique
