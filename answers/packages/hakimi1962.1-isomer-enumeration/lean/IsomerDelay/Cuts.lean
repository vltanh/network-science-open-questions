module

public import IsomerDelay.Graph

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable {s t : V → Bool}

theorem Closed.mono (h : Closed X s) (hYX : Y ≤ X) : Closed Y s :=
  fun i j hij => h i j (lt_of_lt_of_le hij (hYX i j))

theorem closed_add : Closed (X+Y) s ↔ Closed X s ∧ Closed Y s :=
  ⟨fun h => ⟨h.mono (le_add _ _), h.mono (le_add' _ _)⟩, by
    rintro ⟨hx, hy⟩ i j hp
    change 0 < X i j + Y i j at hp
    rcases Nat.add_pos_iff_pos_or_pos.mp hp with h | h
    · exact hx i j h
    · exact hy i j h⟩

theorem Closed.scale (h : Closed X s) (u : ℕ) : Closed (u • X) s := by
  intro i j hp
  apply h
  change 0 < u * X i j at hp
  exact (Nat.pos_of_mul_pos_left hp)

theorem closed_unscale {u : ℕ} (hu : 0 < u) (h : Closed (u • X) s) : Closed X s :=
  fun i j hp => h i j (Nat.mul_pos hu hp)

theorem Closed.xor (h : Closed X s) (g : Closed X t) :
    Closed X (fun i => (s i) ^^ (t i)) := by
  intro i j hp
  simp only [h i j hp, g i j hp]

theorem closed_edge [DecidableEq V] :
    Closed (edge a b) s ↔ s a = s b := by
  refine ⟨fun h => h a b (by simp [edge]), ?_⟩
  intro h i j hpos
  simp only [edge] at hpos
  split at hpos
  · obtain ⟨rfl, rfl⟩ := ‹i = a ∧ j = b›
    exact h
  · split at hpos
    · obtain ⟨rfl, rfl⟩ := ‹i = b ∧ j = a›
      exact h.symm
    · contradiction

variable [Fintype V]

@[simp] theorem cut_mem : s ∈ cuts X ↔ Closed X s := by simp [cuts]

theorem cuts_le (h : X ≤ Y) : cuts Y ⊆ cuts X :=
  fun _ hs => cut_mem.mpr ((cut_mem.mp hs).mono h)

theorem cut_eq (i : X ≤ Y) (h : (cuts X).card ≤ (cuts Y).card) :
    cuts X = cuts Y := (eq_of_subset_of_card_le (cuts_le i) h).symm

theorem Connected.cuts_mono (h : Connected X) (Y : Graph V) : cuts X ⊆ cuts Y := by
  intro s hs
  exact cut_mem.mpr (fun a b _ => h s (cut_mem.mp hs) a b)

theorem Connected.of_count (h : Connected X) (le : (cuts Y).card ≤ (cuts X).card) :
    Connected Y := by
  have e := eq_of_subset_of_card_le (h.cuts_mono Y) le
  intro s hs
  exact h s (cut_mem.mp (e.symm ▸ cut_mem.mpr hs))

theorem split_cuts (h : Closed X t) (ne : t a ≠ t b) :
    (cuts X).card = 2 * #{s ∈ cuts X | s a = s b} := by
  classical
  let flip := fun (s : V → Bool) (i : V) => s i ^^ t i
  have parity (s : V → Bool) : flip s a = flip s b ↔ s a ≠ s b := by
    unfold flip
    cases ea : t a <;> cases eb : t b <;> cases s a <;> cases s b <;>
      simp_all
  have inv : Function.Involutive flip := by
    intro s
    funext i
    simp [flip]
  have maps (s : V → Bool) (hs : s ∈ cuts X) : flip s ∈ cuts X :=
    cut_mem.mpr ((cut_mem.mp hs).xor h)
  have eq : #{s ∈ cuts X | s a = s b} = #{s ∈ cuts X | ¬s a = s b} := by
    apply card_bij (fun s _ => flip s)
    · intro s hs
      obtain ⟨hm, he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨maps s hm, by simpa [parity] using he⟩
    · exact fun _ _ _ _ he => inv.injective he
    · intro s hs
      obtain ⟨hm, he⟩ := mem_filter.mp hs
      exact ⟨flip s, mem_filter.mpr ⟨maps s hm, (parity s).mpr he⟩, inv s⟩
  have count := card_filter_add_card_filter_not (s := cuts X) (fun s => s a = s b)
  omega

variable [DecidableEq V]

theorem cuts_edge (X : Graph V) (a b : V) :
    cuts (X + edge a b) = {s ∈ cuts X | s a = s b} := by
  ext
  simp [closed_add, closed_edge]

theorem cut_half (h : Closed X s) (hn : s a ≠ s b) :
    (cuts X).card = 2 * (cuts (X + edge a b)).card := by
  rw [cuts_edge]
  exact split_cuts h hn

theorem cut_step (X : Graph V) (a b : V) :
    (cuts X).card ≤ 2 * (cuts (X + edge a b)).card := by
  by_cases h : ∃ s, Closed X s ∧ s a ≠ s b
  · obtain ⟨s, hs, ne⟩ := h
    exact (cut_half hs ne).le
  push Not at h
  have sub : cuts X ⊆ cuts (X + edge a b) :=
    fun s hs => cut_mem.mpr (closed_add.mpr
      ⟨cut_mem.mp hs, closed_edge.mpr (h s (cut_mem.mp hs))⟩)
  have := card_le_card sub
  omega

end IsomerDelay
