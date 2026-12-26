module

public import OddDiameter.Walks

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} {G : V → Finset V} {x y z : V} {n k : ℕ}

theorem search_exists (h : Ordinary G n) (x : V) : Nonempty (Search G x n) := by
  have route : ∀ v, ∃ t, Walk G x v t := by
    intro v
    obtain ⟨t, _, w⟩ := h x v
    exact ⟨t, w⟩
  let d := fun v => Nat.find (route v)
  have best : ∀ v t, Walk G x v t → d v ≤ t := fun v _ w => Nat.find_min' (route v) w
  have found : ∀ v, Walk G x v (d v) := fun v => Nat.find_spec (route v)
  have parent : ∀ v, ∃ u, v ≠ x → v ∈ G u ∧ d u + 1 = d v := by
    intro v
    by_cases he : v = x
    · exact ⟨x, fun h => False.elim (h he)⟩
    have w := found v
    cases hd : d v with
    | zero => rw [hd] at w; exact False.elim (he w.zero.symm)
    | succ k =>
      rw [hd] at w
      obtain ⟨u, hu, hw⟩ := w.last
      have ht := best _ _ hw
      have hs := best _ _ ((found u).snoc hu)
      exact ⟨u, fun _ => ⟨hu, by omega⟩⟩
  refine ⟨d, fun v => Classical.choose (parent v), Nat.eq_zero_of_le_zero (best _ _ (.stop _)),
    ?_, best, found, fun v hv => (Classical.choose_spec (parent v) hv).2,
    fun v hv => (Classical.choose_spec (parent v) hv).1⟩
  intro v
  obtain ⟨t, ht, hw⟩ := h x v
  exact (best _ _ hw).trans ht

namespace Search

lemma branch_depth (T : Search G x n) (hr : Run G x y k) (hz : Branch G z) :
    k ≤ T.level z := by
  by_contra! he
  have ht := hr.before (T.found z) he
  unfold Branch at hz
  omega

lemma terminal_depth (T : Search G x n) (hr : Run G x y k) (hy : Branch G y) :
    T.level y = k := le_antisymm (T.best _ _ hr.walk) (T.branch_depth hr hy)

lemma later (T : Search G x n) (hr : Run G x y k) (hz : Branch G z) (he : z ≠ y) :
    k + 1 ≤ T.level z := by
  have ht := T.branch_depth hr hz
  by_contra hh
  have hw := hr.remainder (T.found z) ht
  rw [show T.level z - k = 0 by omega] at hw
  exact he hw.zero.symm

variable [Fintype V] {T : Search G x n}

lemma child : z ∈ T.children y ↔ z ≠ x ∧ T.parent z = y := by simp [children]

lemma next_level (hz : z ∈ T.children y) : T.level z = T.level y + 1 := by
  obtain ⟨hne, rfl⟩ := child.mp hz
  exact (T.earlier _ hne).symm

lemma subtree (T : Search G x n) (y : V) : T.children y ⊆ G y := by
  intro z hz
  obtain ⟨hne, rfl⟩ := child.mp hz
  exact T.link _ hne

lemma slots (T : Search G x n) (y : V) :
    T.unused y + (T.children y).card = (G y).card :=
  card_sdiff_add_card_eq_card (T.subtree _)

lemma all_children (hu : T.unused y = 0) : T.children y = G y :=
  eq_of_subset_of_card_le (T.subtree _) (by have hh := T.slots y; omega)

lemma unused_pos (he : z ∈ G y) (hc : z ∉ T.children y) : 0 < T.unused y :=
  card_pos.mpr ⟨z, mem_sdiff.mpr ⟨he, hc⟩⟩

end Search

end OddDiameter
