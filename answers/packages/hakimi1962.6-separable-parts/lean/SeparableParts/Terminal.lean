module

public import SeparableParts.Assemble

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


def EndSet (A : Adj) (W U : Finset ℕ) : Prop :=
  2 ≤ U.card ∧ ∃ r ∈ U, ∀ x ∈ U, x ≠ r → ∀ y ∈ W, 0 < A x y → y ∈ U

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ} {b c r : ℕ} {s t : Multiset ℕ}

theorem Closed.compl (h : Closed A V U) (ha : Undirected A) :
    Closed A V (V \ U) := by
  intro x hx y hy ht
  rcases mem_sdiff.mp hx with ⟨hv,hn⟩
  exact mem_sdiff.mpr ⟨hy,fun hh => hn (h y hh x hv (by rwa [ha.symm]))⟩

theorem apart (ha : Undirected A) (h : ¬Connected A V) (r : ℕ) :
    ∃ U ⊂ V, U.Nonempty ∧ Closed A V U ∧ r ∉ U := by
  unfold Connected at h
  push Not at h
  obtain ⟨U,hu,hn,hc,he⟩ := h
  have hs : ¬V ⊆ U := fun ht => he (Subset.antisymm hu ht)
  by_cases hr : r ∈ U
  · refine ⟨V \ U,?_,sdiff_nonempty.mpr hs,hc.compl ha,by simp [hr]⟩
    exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨r,hu hr,by simp [hr]⟩
  exact ⟨U,ssubset_def.mpr ⟨hu,hs⟩,hn,hc,hr⟩

theorem closed_order (ha : Undirected A) (hp : ∀ x ∈ V, 0 < row A V x)
    (hu : U ⊆ V) (hne : U.Nonempty) (hc : Closed A V U) :
    2 ≤ U.card := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,he⟩ := neighbor (hp _ (hu hx))
  exact one_lt_card.mpr ⟨x,hx,y,hc x hx y hy he,by rintro rfl;rw [ha.diag] at he;omega⟩

theorem minimal_end (ha : Undirected A) (hp : ∀ x ∈ W, 0 < row A W x)
    (hu : U ⊆ W) (h : EndSet A W U)
    (hm : ∀ V ⊆ W, EndSet A W V → U.card ≤ V.card) : Nonseparable A U := by
  obtain ⟨hn,r,hr,he⟩ := h
  refine ⟨hn,?_,?_⟩
  · by_contra hf
    obtain ⟨V,hs,hv,hc,hne⟩ := apart ha hf r
    have hw := hs.1.trans hu
    have hc' : Closed A W V := by
      intro x hx y hy hxy
      exact hc x hx y (he x (hs.1 hx) (fun h => hne (h ▸ hx)) y hy hxy) hxy
    have hk := closed_order ha hp hw hv hc'
    obtain ⟨z,hz⟩ := hv
    exact (card_lt_card hs).not_ge (hm V hw ⟨hk,z,hz,fun x hx _ => hc' x hx⟩)
  intro x hx
  by_contra hf
  obtain ⟨V,hs,hv,hc,hne⟩ := apart ha hf r
  have ht := hs.1.trans (erase_subset x U)
  have hw := insert_subset (hu hx) (ht.trans hu)
  have hx' : x ∉ V := fun h => notMem_erase x U (hs.1 h)
  have hk : 2 ≤ (insert x V).card := by rw [card_insert_of_notMem hx'];have := card_pos.mpr hv;omega
  have ha' : EndSet A W (insert x V) := by
    refine ⟨hk,x,mem_insert_self ..,?_⟩
    intro z hz hzx y hy hzy
    have hz' := (mem_insert.mp hz).resolve_left hzx
    have hmy := he z (ht hz') (fun h => hne (h ▸ hz')) y hy hzy
    by_cases hyx : y=x
    · exact mem_insert.mpr (.inl hyx)
    exact mem_insert_of_mem (hc z hz' y (mem_erase.mpr ⟨hyx,hmy⟩) hzy)
  have := hm _ hw ha'
  have := card_lt_card hs
  have := card_erase_add_one hx
  have := card_insert_le x V
  omega

theorem terminal_exists (ha : Undirected A) (hn : W.Nonempty)
    (hp : ∀ x ∈ W, 0 < row A W x) :
    ∃ U ⊆ W, Nonseparable A U ∧ ∃ r ∈ U, Separate A (U.erase r) (W \ U) := by
  let F := W.powerset.filter (EndSet A W)
  have hi : W ∈ F := by
    have hk := closed_order ha hp (Subset.refl W) hn (fun _ _ _ hy _ => hy)
    obtain ⟨r,hr⟩ := hn
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hk,r,hr,fun _ _ _ _ hy _ => hy⟩
  obtain ⟨U,hu,hm⟩ := F.exists_min_image card ⟨_,hi⟩
  obtain ⟨hu,h⟩ := mem_filter.mp hu
  have hw := mem_powerset.mp hu
  have ht := minimal_end ha hp hw h
    (fun V hv he => hm V (mem_filter.mpr ⟨mem_powerset.mpr hv,he⟩))
  obtain ⟨_,r,hr,he⟩ := h
  refine ⟨U,hw,ht,r,hr,?_⟩
  intro x hx y hy
  obtain ⟨hxr,hx⟩ := mem_erase.mp hx
  obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
  exact Nat.eq_zero_of_not_pos (fun hxy => hny (he x hx hxr y hy hxy))

theorem decomposition {W : Finset ℕ} (ha : Undirected A)
    (hp : ∀ x ∈ W, 0 < row A W x) : ∃ b c, Division A W b c := by
  rcases W.eq_empty_or_nonempty with rfl | hn
  · exact ⟨_,_,.empty⟩
  obtain ⟨U,hu,hb,r,hr,hs⟩ := terminal_exists ha hn hp
  let V := W \ U
  have he : U ∪ V = W := union_sdiff_of_subset hu
  have hd : Disjoint U V := sdiff_disjoint.symm
  have ht : V.card+1 < W.card := by
    have := hb.order
    have hc := card_union_of_disjoint hd
    rw [he] at hc
    omega
  by_cases h : Separate A U V
  · have hv : ∀ x ∈ V, 0 < row A V x := by
      intro x hx
      have hr := (h.flip ha).row_eq hd.symm hx
      rw [union_comm,he] at hr
      rw [← hr]
      exact hp x (sdiff_subset hx)
    obtain ⟨b,c,hc⟩ := decomposition ha hv
    exact ⟨_,_,he ▸ Division.isolated hd h hb hc⟩
  have hn' : r ∉ V := disjoint_left.mp hd hr
  have hdel : Disjoint (U.erase r) V := disjoint_left.mpr
    (fun _ hz => disjoint_left.mp hd (mem_of_mem_erase hz))
  have hj : insert r (U.erase r ∪ V) = W := by
    rw [← insert_union,insert_erase hr,he]
  have hv : ∀ z ∈ insert r V, 0 < row A (insert r V) z := by
    intro z hz
    rcases mem_insert.mp hz with hz | hz
    · subst z
      unfold Separate at h
      push Not at h
      obtain ⟨x,hx,y,hy,hne⟩ := h
      have hx' : x=r := by
        by_contra hw
        exact hne (hs x (mem_erase.mpr ⟨hw,hx⟩) y hy)
      subst x
      exact (Nat.pos_of_ne_zero hne).trans_le (row_upper (mem_insert_of_mem hy))
    have hq := (hs.flip ha).row_join hdel.symm hn' (notMem_erase r U) hz
    rw [union_comm,hj] at hq
    rw [← hq]
    exact hp z (sdiff_subset hz)
  obtain ⟨b,c,hc⟩ := decomposition ha hv
  rw [← hj]
  exact ⟨_,_,.attach hdel (notMem_erase r U) hn' hs (by rwa [insert_erase hr]) hc⟩
termination_by W.card
decreasing_by
  · exact lt_trans (Nat.lt_succ_self V.card) ht
  · exact lt_of_le_of_lt (card_insert_le r V) ht

end SeparableParts.Graph
