module

public import BalancedExchange.Colors

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q : V → Option B} {A S T : Finset V} {i j : B} {u : V}

abbrev tally (p : V → Option B) (S : Finset V) (i : B) := countAt p S (some i)

def High (p : V → Option B) (S : Finset V) (i : B) : Prop :=
  ∀ j, tally p S j ≤ tally p S i

def Low (p : V → Option B) (S : Finset V) (i : B) : Prop :=
  ∀ j, tally p S i ≤ tally p S j

def Shift (p q : V → Option B) (S : Finset V) (a b : Option B) : Prop :=
  ∀ i : B, tally q S i - tally p S i = tick b (some i) - tick a (some i)

theorem Shift.enlarge {a b : Option B} (h : Shift p q S a b)
    (inside : LocalTo p q S) (sub : S ⊆ T) : Shift p q T a b := by
  intro i
  rw [inside.enlarge sub]
  exact h i

theorem Shift.loss (h : Shift p q S (some i) none)
    (good : Equitable p S) (big : High p S i) : Equitable q S := by
  intro s t
  have hs := h s
  have ht := h t
  have near := good s t
  have le := big s
  by_cases si : i = s <;> by_cases ti : i = t <;>
    simp [tick, si, ti] at hs ht <;> unfold tally at * <;> grind

theorem Shift.gain (h : Shift p q S none (some i))
    (good : Equitable p S) (small : Low p S i) : Equitable q S := by
  intro s t
  have hs := h s
  have ht := h t
  have near := good s t
  have le := small t
  by_cases si : i = s <;> by_cases ti : i = t <;>
    simp [tick, si, ti] at hs ht <;> unfold tally at * <;> grind

theorem Shift.switch (h : Shift p q S (some i) (some j))
    (good : Equitable p S) (sur : tally p S j < tally p S i) : Equitable q S := by
  have top : High p S i := fun t => by have := good t j; unfold tally at *; omega
  have bot : Low p S j := fun t => by have := good i t; unfold tally at *; omega
  have len := good i j
  intro s t
  have hs := h s
  have ht := h t
  have near := good s t
  have le := top s
  have ge := bot t
  simp only [tick, Option.some.injEq] at hs ht
  unfold tally at *
  grind

theorem equitable_congr (eq : ∀ x ∈ S, p x = q x) (ok : Equitable p S) : Equitable q S := by
  intro i j
  rw [← count_agree eq, ← count_agree eq]
  exact ok i j

def paint (p : V → Option B) (u : V) (b : Option B) (x : V) :=
  if x = u then b else p x

theorem painted {a b : Option B} (hu : u ∈ S) (h : p u = a) :
    Shift p (paint p u b) S a b := by
  intro i
  unfold tally
  rw [count_sum, count_sum, ← sum_sub_distrib, sum_eq_single_of_mem u hu]
  · simp [paint, h]
  · intro v _ ne
    simp [paint, ne]

theorem paint_edits (p : V → Option B) (u : V) (b : Option B) :
    edits p (paint p u b) ≤ 1 := by
  rw [edits, card_le_one]
  intro v hv t ht
  simp only [paint] at *
  grind

omit [DecidableEq B] [Fintype V] in
theorem paint_local (hu : u ∈ S) (b : Option B) : LocalTo p (paint p u b) S := by
  intro v hv
  exact ite_eq_right (show v ≠ u by grind)

end BalancedExchange
