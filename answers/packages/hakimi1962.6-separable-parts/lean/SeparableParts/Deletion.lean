module

public import SeparableParts.Components

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


noncomputable def dropSum (A : Adj) (V : Finset ℕ) : ℕ :=
  ∑ x ∈ V, components A (V.erase x)

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ} {b c r : ℕ} {s t : Multiset ℕ}

theorem Separate.left_del (h : Separate A U V) (x : ℕ) : Separate A (U.erase x) V :=
  fun _ hz => h _ (mem_of_mem_erase hz)

theorem Separate.right_del (h : Separate A U V) (x : ℕ) : Separate A U (V.erase x) :=
  fun _ hz _ hw => h _ hz _ (mem_of_mem_erase hw)

theorem Nonseparable.nonempty (h : Nonseparable A U) : U.Nonempty :=
  card_pos.mp ((by decide : 0 < 2).trans_le h.order)

theorem Nonseparable.deleted (h : Nonseparable A U) (hx : x ∈ U) :
    (U.erase x).Nonempty := by
  have := h.order
  rw [← card_pos,card_erase_of_mem hx]
  omega

theorem drop_separate (ha : Undirected A) (hd : Disjoint U V) (hs : Separate A U V)
    (hb : Nonseparable A U) :
    dropSum A (U ∪ V) = U.card*(components A V+1)+dropSum A V+V.card := by
  have hu : ∀ x ∈ U, components A ((U ∪ V).erase x) = components A V+1 := by
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd hx)]
    exact components_separate ha (Disjoint.mono_left (erase_subset ..) hd)
      (hs.left_del x) (hb.delete x hx) (hb.deleted hx)
  have hv : ∀ x ∈ V, components A ((U ∪ V).erase x) = components A (V.erase x)+1 := by
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd.symm hx)]
    exact components_separate ha (Disjoint.mono_right (erase_subset ..) hd)
      (hs.right_del x) hb.whole hb.nonempty
  unfold dropSum
  rw [sum_union hd,sum_congr rfl hu,sum_congr rfl hv]
  simp [sum_add_distrib,add_assoc,Nat.mul_add]

theorem drop_join (ha : Undirected A) (hd : Disjoint U V)
    (hr : r ∉ U) (ht : r ∉ V) (hs : Separate A U V)
    (hb : Nonseparable A (insert r U)) :
    dropSum A (insert r (U ∪ V)) =
      U.card*components A (insert r V) + dropSum A (insert r V) + 1 := by
  have hu : ∀ x ∈ U, components A ((insert r (U ∪ V)).erase x) =
      components A (insert r V) := by
    intro x hx
    have hne : r ≠ x := fun he => hr (he.symm ▸ hx)
    have hc := hb.delete x (mem_insert_of_mem hx)
    rw [erase_insert_of_ne hne] at hc ⊢
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd hx)]
    exact components_join ha (Disjoint.mono_left (erase_subset ..) hd)
      (fun h => hr (mem_of_mem_erase h)) (hs.left_del x) hc
  have hv : ∀ x ∈ V, components A ((insert r (U ∪ V)).erase x) =
      components A ((insert r V).erase x) := by
    intro x hx
    have hne : r ≠ x := fun he => ht (he.symm ▸ hx)
    rw [erase_insert_of_ne hne,erase_insert_of_ne hne,erase_union_distrib,
      erase_eq_of_notMem (disjoint_left.mp hd.symm hx)]
    exact components_join ha (Disjoint.mono_right (erase_subset ..) hd) hr (hs.right_del x) hb.whole
  have hc := hb.delete r (mem_insert_self ..)
  have hn := hb.deleted (mem_insert_self ..)
  rw [erase_insert hr] at hc hn
  have hw : r ∉ U ∪ V := by simp [hr,ht]
  unfold dropSum
  rw [sum_insert hw,erase_insert hw,sum_union hd,sum_congr rfl hu,sum_congr rfl hv,
      sum_insert ht,erase_insert ht,components_separate ha hd hs hc hn,sum_const]
  simp
  omega

theorem Division.invariant (h : Division A V b c) (ha : Undirected A) :
    (shores A V).card = 2^c ∧ dropSum A V+c = c*V.card+b := by
  induction h with
  | empty =>
    have he : shores A ∅ = {∅} := by ext;simp [Closed]
    simp [he,dropSum]
  | @isolated U V b c hd hs hl _ ih =>
    have hc : components A V = c := by rw [components,ih.1,Nat.log2_two_pow]
    rw [shores_separate ha hd hs hl.whole hl.nonempty,ih.1,pow_succ,
      drop_separate ha hd hs hl,hc,card_union_of_disjoint hd]
    exact ⟨by ring,by linarith [ih.2]⟩
  | @attach U V b c r hd hu hv hs hl _ ih =>
    have hc : components A (insert r V) = c := by rw [components,ih.1,Nat.log2_two_pow]
    rw [shores_join ha hd hu hs hl.whole,ih.1,drop_join ha hd hu hv hs hl,hc,
      card_insert_of_notMem (by simp [hu,hv]),card_union_of_disjoint hd]
    rw [card_insert_of_notMem hv] at ih
    exact ⟨rfl,by linarith [ih.2]⟩

theorem Division.unique (h : Division A V b c) (ha : Undirected A) :
    blocks A V = b ∧ components A V = c := by
  have he := h.invariant ha
  have hc : components A V = c := by rw [components,he.1,Nat.log2_two_pow]
  refine ⟨?_,hc⟩
  change dropSum A V+components A V-components A V*V.card=b
  rw [hc,he.2]
  omega

theorem division_iff (ha : Undirected A) (hp : ∀ z ∈ V, 0 < row A V z) (b c : ℕ) :
    Division A V b c ↔ blocks A V=b ∧ components A V=c := by
  constructor
  · exact fun h => h.unique ha
  rintro ⟨rfl,rfl⟩
  obtain ⟨b,c,h⟩ := decomposition ha hp
  rw [(h.unique ha).1,(h.unique ha).2]
  exact h

theorem connected_iff_one (ha : Undirected A) (hp : ∀ z ∈ V, 0 < row A V z) (hn : V.Nonempty) :
    Connected A V ↔ components A V=1 := by
  have h0 : ∅ ∈ shores A V := mem_shores.mpr ⟨empty_subset _,by simp [Closed]⟩
  have h1 : V ∈ shores A V := mem_shores.mpr ⟨Subset.refl _,fun _ _ _ hy _ => hy⟩
  have hne := ne_empty_iff_nonempty.mpr hn
  have hh : ({∅,V} : Finset (Finset ℕ)).card = 2 := by simp [Ne.symm hne]
  constructor
  · intro hc
    have hsub : shores A V = {∅,V} := by
      ext U
      constructor
      · intro h
        obtain ⟨hu,ht⟩ := mem_shores.mp h
        rcases U.eq_empty_or_nonempty with rfl | hn
        · simp
        rw [hc U hu hn ht]
        simp
      intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact h0
      exact h1
    rw [components,hsub,hh]
    decide
  intro hc
  obtain ⟨b,c,h⟩ := decomposition ha hp
  have he := (h.invariant ha).1
  rw [← (h.unique ha).2,hc,pow_one] at he
  have hs : ({∅,V} : Finset (Finset ℕ)) ⊆ shores A V :=
    insert_subset h0 (singleton_subset_iff.mpr h1)
  have hset := eq_of_subset_of_card_le hs (by omega)
  intro U hu hne' ht
  have hm : U ∈ shores A V := mem_shores.mpr ⟨hu,ht⟩
  rw [← hset,mem_insert,mem_singleton] at hm
  exact hm.resolve_left (ne_empty_iff_nonempty.mpr hne')

end SeparableParts.Graph
