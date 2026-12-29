module

public import PathCover.Capacity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

/-- Hall matching on vertices and rectangles. See `lem:matching`. -/
theorem matching (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hm : 2 ≤ m) (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p)
    (hn : Nested S) : ∃ f, Route S f := by
  let E (x : V ⊕ Box V) := univ.filter fun y =>
    if Live S x then Live S y ∧ Link x y else y = x
  have H : ∀ U : Finset (V ⊕ Box V), #U ≤ #(U.biUnion E) := by
    intro U
    let T := U.biUnion E
    let A := (U \ T).toRight
    have reach {x y : V ⊕ Box V} (hx : x ∈ U) (ha : Live S x) (hl : Live S y)
        (he : Link x y) : y ∈ T :=
      mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, by rw [ite_eq_left ha]; exact ⟨hl, he⟩⟩⟩
    have first : (U \ T).toLeft = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hu, hn'⟩ := mem_sdiff.mp (mem_toLeft.mp hx)
      exact hn' (reach hu trivial trivial trivial)
    have lost {p} (hp : p ∈ A) : Sum.inr p ∈ U ∧ Sum.inr p ∉ T :=
      mem_sdiff.mp (mem_toRight.mp hp)
    have active : A ⊆ S := by
      intro p hp
      by_contra h
      have h' : ¬Live S (.inr p) := h
      apply (lost hp).2
      exact mem_biUnion.mpr ⟨_, (lost hp).1, mem_filter.mpr
        ⟨mem_univ _, by rw [ite_eq_right h']⟩⟩
    have order {p q} (hp : p ∈ A) (hq : q ∈ A) (he : Before p q) : p = q := by
      by_contra ne
      exact (lost hq).2 (reach (lost hp).1 (active hp) (active hq) ⟨ne, he⟩)
    have dis : ∀ p ∈ A, ∀ q ∈ A, Touch p q → p = q := by
      intro p hp q hq h
      exact (hn p (active hp) q (active hq) h).elim (order hp hq) (fun he => (order hq hp he).symm)
    obtain ⟨h₁, h₂⟩ := projections V G m A hm hb (fun p hp => ht p (active hp)) dis
    apply card_sdiff_le_card_sdiff_iff.mp
    change #(U \ T) ≤ #(T \ U)
    rw [← card_toLeft_add_card_toRight (u := U \ T), first, card_empty, zero_add]
    refine le_trans ?_ (card_toLeft_le (u := T \ U))
    by_cases h : ∃ x : V, Sum.inl x ∈ U
    · obtain ⟨x, hx⟩ := h
      refine h₁.trans (card_le_card ?_)
      intro a ha
      obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
      exact mem_toLeft.mpr (mem_sdiff.mpr ⟨reach hx trivial trivial trivial, fun hu =>
        (lost hp).2 (reach hu trivial (active hp) ha)⟩)
    · refine h₂.trans (card_le_card ?_)
      intro a ha
      obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
      exact mem_toLeft.mpr (mem_sdiff.mpr
        ⟨reach (lost hp).1 (active hp) trivial ha, fun hu => h ⟨a, hu⟩⟩)
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' E).mp H
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, fun x => ?_⟩
  exact (mem_filter.mp (he x)).2

end PathCover
