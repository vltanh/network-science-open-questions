module

public import EdgeOrders.Slots

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Pairing

variable {V : Type} [LinearOrder V] [ft : Fintype V] {j : V → ℕ} {q : ℕ}

omit ft

variable {π : Layout j q} {x y : Slot q}

/-- Exchange two point labels, retaining the fixed pairing on slots. -/
def switch (π : Layout j q) (x y : Slot q) : Layout j q := (Equiv.swap x y).trans π

section
omit [LinearOrder V]

@[simp] theorem switch_twice (π : Layout j q) (x y : Slot q) :
    switch (switch π x y) x y = π := by
  apply Equiv.ext
  intro z
  simp [switch]

theorem switch_comm (π : Layout j q) (x y : Slot q) :
    switch π x y = switch π y x := by rw [switch, switch, Equiv.swap_comm]

@[simp] theorem switch_left (π : Layout j q) (x y : Slot q) :
    label (switch π x y) x = label π y := by simp [label, switch]

@[simp] theorem switch_right (π : Layout j q) (x y : Slot q) :
    label (switch π x y) y = label π x := by simp [label, switch]

end

theorem separate (h : allows π x y) : label π x ≠ label π y := by
  intro heq
  apply h.1
  rw [← heq, touch_symm]
  exact touch_slot π x

theorem allows_symm (h : allows π x y) : allows π y x :=
  ⟨fun ht => h.2 ((touch_symm _ _ _).mp ht), fun ht => h.1 ((touch_symm _ _ _).mp ht)⟩

theorem allows_mate (h : allows π x y) : allows π (mate x) (mate y) := by
  simpa [allows, and_comm] using h

theorem far_mate (h : allows π x y) : mate x ≠ y :=
  fun he => h.1 (.inl (congrArg _ he))

theorem mate_label (h : allows π x y) :
    label (switch π x y) (mate x) = label π (mate x) := by
  simp [label, switch, Equiv.swap_apply_of_ne_of_ne (mate_ne x) (far_mate h)]

omit [LinearOrder V] in
theorem link_stay {z : Slot q} (hx : z ≠ x) (hy : z ≠ y)
    (hu : z ≠ mate x) (hv : z ≠ mate y) : link (switch π x y) z = link π z := by
  have hm : mate z ≠ x := fun he => hu (by simpa using congrArg mate he)
  have hn : mate z ≠ y := fun he => hv (by simpa using congrArg mate he)
  simp [link, label, switch, Equiv.swap_apply_of_ne_of_ne hx hy,
    Equiv.swap_apply_of_ne_of_ne hm hn]

theorem retains (h : allows π x y) (hb : bad π x) :
    touch (switch π x y) (label π x) (label π (mate x)) := by
  by_cases hl : label π x = label π (mate x)
  · exact .inl hl
  obtain ⟨z,hz,he⟩ := hb.resolve_left hl
  have h1 : label π z = label π x := congrArg Prod.fst he
  have h2 : z ≠ y := fun hzy => separate h (h1.symm.trans (congrArg _ hzy))
  have h3 : z ≠ mate x := fun hzx => hl (h1.symm.trans (congrArg _ hzx))
  have h4 : z ≠ mate y := fun hzy => h.2 (.inl (h1.symm.trans (congrArg _ hzy)))
  exact .inr ((arc_iff _ _).mpr ⟨hl,z,(link_stay hz h2 h3 h4).trans he⟩)

theorem switched_back (h : allows π x y) (hb : bad π x) :
    touch (switch π x y) (label (switch π x y) (mate x)) (label (switch π x y) y) := by
  rw [switch_right, mate_label h, touch_symm]
  exact retains h hb

theorem fresh (h : allows π x y) : link (switch π x y) x ∈
    arcs (switch π x y) \ arcs π := by
  apply mem_sdiff.mpr
  have ht : ¬touch π (label (switch π x y) x) (label (switch π x y) (mate x)) := by
    rw [switch_left, mate_label h, touch_symm]
    exact h.1
  exact ⟨(arc_iff _ _).mpr ⟨fun he => ht (.inl he),x,rfl⟩, fun he => ht (.inr he)⟩

private def both (a : V × V) : Finset (V × V) := {a, a.swap}

private theorem both_card (a : V × V) : (both a).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

private theorem both_gain {π ρ : Layout j q} {a : V × V} (ha : a ∈ arcs ρ \ arcs π) :
    both a ⊆ arcs ρ \ arcs π ∧ (both a).card = 2 := by
  constructor
  · intro b hb
    obtain rfl|rfl := mem_insert.mp hb
      |>.imp id mem_singleton.mp
    · exact ha
    simpa [swap_arc] using ha
  have hn : a ≠ a.swap :=
    fun he => ((arc_iff _ _).mp (mem_sdiff.mp ha).1).1 (congrArg Prod.fst he)
  simp [both, hn]

private theorem gain_two (h : allows π x y) :
    2 ≤ (arcs (switch π x y) \ arcs π).card :=
  (both_gain (fresh h)).2.ge.trans (card_le_card (both_gain (fresh h)).1)

private theorem gain_four (h : allows π x y) (hy : label π y ≠ label π (mate y)) :
    4 ≤ (arcs (switch π x y) \ arcs π).card := by
  let ρ := switch π x y
  have ha : link ρ x ∈ arcs ρ \ arcs π := fresh h
  have hb : link ρ y ∈ arcs ρ \ arcs π := by
    unfold ρ
    rw [switch_comm]
    exact fresh (allows_symm h)
  have h1 : (link ρ x).1 ≠ (link ρ y).1 := by
    change label ρ x ≠ label ρ y
    simpa [ρ] using (separate h).symm
  have h2 : (link ρ x).1 ≠ (link ρ y).2 := by
    change label ρ x ≠ label ρ (mate y)
    unfold ρ
    rw [switch_left, switch_comm, mate_label (allows_symm h)]
    exact hy
  have hd : Disjoint (both (link ρ x)) (both (link ρ y)) := by
    apply disjoint_left.mpr
    intro a hx hy'
    simp only [both, mem_insert, mem_singleton] at hx hy'
    rcases hx with rfl|rfl <;> rcases hy' with he|he
    · exact h1 (congrArg Prod.fst he)
    · exact h2 (congrArg Prod.fst he)
    · exact h2 (congrArg Prod.snd he)
    exact h1 (congrArg Prod.snd he)
  obtain ⟨hax,hac⟩ := both_gain ha
  obtain ⟨hby,hbc⟩ := both_gain hb
  have hu := card_le_card (union_subset hax hby)
  rw [card_union_of_disjoint hd, hac, hbc] at hu
  exact hu

private theorem lost {a : V × V} (ha : a ∈ arcs π \ arcs (switch π x y)) :
    a ∈ both (link π x) ∨ a ∈ both (link π y) := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp ha
  obtain ⟨hl,z,rfl⟩ := (arc_iff _ _).mp hi
  by_cases hx : z = x
  · exact .inl (by simp [both, hx])
  by_cases hy : z = y
  · exact .inr (by simp [both, hy])
  by_cases hu : z = mate x
  · exact .inl (by simp [both, hu])
  by_cases hv : z = mate y
  · exact .inr (by simp [both, hv])
  exact (hn ((arc_iff _ _).mpr ⟨hl,z,link_stay hx hy hu hv⟩)).elim

private theorem loss_four (π : Layout j q) (x y : Slot q) :
    (arcs π \ arcs (switch π x y)).card ≤ 4 := by
  refine (card_le_card (show arcs π \ arcs (switch π x y) ⊆
    both (link π x) ∪ both (link π y) from fun _ ha => mem_union.mpr (lost ha))).trans ?_
  exact (card_union_le _ _).trans (Nat.add_le_add (both_card _) (both_card _))

private theorem lost_bad {a : V × V} (h : allows π x y) (hb : bad π x)
    (ha : a ∈ arcs π \ arcs (switch π x y)) :
    a ∈ both (link π y) ∧ label π y ≠ label π (mate y) := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp ha
  have hl := ((arc_iff _ _).mp hi).1
  have hy : a ∈ both (link π y) := by
    rcases lost ha with hx|hy
    · have ht := retains h hb
      simp only [both, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (hn (ht.resolve_left hl)).elim
      exact (hn ((swap_arc _ _).mpr (ht.resolve_left hl.symm))).elim
    exact hy
  refine ⟨hy,?_⟩
  simp only [both, mem_insert, mem_singleton] at hy
  rcases hy with rfl|rfl
  · exact hl
  exact hl.symm

private theorem arc_balance (π ρ : Layout j q) :
    (arcs π).card + (arcs ρ \ arcs π).card = (arcs ρ).card + (arcs π \ arcs ρ).card := by
  have a := card_sdiff_add_card_inter (arcs π) (arcs ρ)
  have b := card_sdiff_add_card_inter (arcs ρ) (arcs π)
  rw [inter_comm] at b
  omega

/-- A bad source permits an exchange that strictly increases the support. -/
theorem bad_decrease (h : allows π x y) (hb : bad π x) :
    (support π).card < (support (switch π x y)).card := by
  have ht := arc_balance π (switch π x y)
  rw [arc_card, arc_card] at ht
  by_cases hy : label π y = label π (mate y)
  · have hz : arcs π \ arcs (switch π x y) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ha => (lost_bad h hb ha).2 hy
    rw [hz, card_empty] at ht
    have := gain_two h
    omega
  have hu := gain_four h hy
  have hl : (arcs π \ arcs (switch π x y)).card ≤ 2 :=
    (card_le_card (show arcs π \ arcs (switch π x y) ⊆ both (link π y)
      from fun _ ha => (lost_bad h hb ha).1)).trans (both_card _)
  omega

/-- A switch between admissible slots preserves full support. -/
theorem keeps_full (h : allows π x y) (hc : (support π).card = q) :
    (support (switch π x y)).card = q := by
  have hs := support_le (switch π x y)
  by_cases hy : label π y = label π (mate y)
  · have hb := bad_decrease (allows_symm h) (.inl hy)
    rw [switch_comm] at hb
    omega
  have hu := gain_four h hy
  have hl := loss_four π x y
  have ht := arc_balance π (switch π x y)
  rw [arc_card, arc_card] at ht
  omega

end Pairing

end EdgeOrders
