module

public import LevelGrowth.Embeddings

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

namespace Marker

abbrev Letter (q r : ℕ) := Fin q ⊕ Fin r

variable {q r : ℕ}

def select (s : Finset α) (k : ℕ) : Finset α :=
  (exists_subset_card_eq (min_le_right k s.card)).choose

private theorem select_subset (s : Finset α) (k : ℕ) : select s k ⊆ s :=
  (exists_subset_card_eq (min_le_right k s.card)).choose_spec.1

private theorem select_card (s : Finset α) (k : ℕ) (h : k ≤ s.card) :
    (select s k).card = k := by
  exact (exists_subset_card_eq (min_le_right k s.card)).choose_spec.2.trans (min_eq_left h)

def push (s : Finset (List (Letter q r))) : Finset (List (Letter q r)) :=
  (univ ×ˢ s).image (fun p : Fin q × List (Letter q r) => p.2 ++ [Sum.inl p.1])

private theorem splitLast (x y : List α) (a b : α) (h : x ++ [a] = y ++ [b]) :
    x = y ∧ a = b := by
  have he := congrArg List.length h
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at he
  exact ⟨List.append_inj_left h he, List.singleton_inj.mp (List.append_inj_right h he)⟩

private theorem push_card (s : Finset (List (Letter q r))) :
    (push s).card = q * s.card := by
  unfold push
  rw [card_image_of_injective, card_product, card_univ, Fintype.card_fin]
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  obtain ⟨rfl, h'⟩ := splitLast x y (Sum.inl a) (Sum.inl b) h
  rw [Sum.inl.inj h']

/-- A marker followed by n ordinary letters. -/
def marked (q : ℕ) (b : ℕ → ℕ) : ℕ → Finset (List (Letter q (b 0)))
  | 0 => univ.image (fun j : Fin (b 0) => [Sum.inr j])
  | n + 1 => select (push (marked q b n)) (b (n + 1))

theorem marked_card (q : ℕ) (b : ℕ → ℕ) (hb : ∀ n, b (n + 1) ≤ q * b n) (n : ℕ) :
    (marked q b n).card = b n := by
  induction n with
  | zero =>
    rw [marked, card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun _ _ h => Sum.inr.inj (List.singleton_inj.mp h)
  | succ n ih =>
    rw [marked]
    apply select_card
    rw [push_card, ih]
    exact hb n

theorem marked_trim (q : ℕ) (b : ℕ → ℕ) (n : ℕ) (x : List (Letter q (b 0)))
    (a : Letter q (b 0)) (h : x ++ [a] ∈ marked q b (n + 1)) : x ∈ marked q b n := by
  rw [marked] at h
  have he := select_subset _ _ h
  obtain ⟨⟨i, y⟩, hm, hxy⟩ := mem_image.mp he
  obtain ⟨rfl, _⟩ := splitLast x y a (Sum.inl i) hxy.symm
  exact (mem_product.mp hm).2

theorem marked_form (q : ℕ) (b : ℕ → ℕ) (n : ℕ) (x : List (Letter q (b 0)))
    (hx : x ∈ marked q b n) :
    ∃ j : Fin (b 0), ∃ t : List (Fin q), t.length = n ∧ x = Sum.inr j :: t.map Sum.inl := by
  induction n generalizing x with
  | zero =>
    rw [marked] at hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ⟨j, [], rfl, rfl⟩
  | succ n ih =>
    rw [marked] at hx
    obtain ⟨⟨i, y⟩, hm, rfl⟩ := mem_image.mp (select_subset _ _ hx)
    obtain ⟨j, t, ht, rfl⟩ := ih y (mem_product.mp hm).2
    exact ⟨j, t ++ [i], by simp [ht], by simp⟩

end Marker

end LevelGrowth
