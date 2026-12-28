module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Group

/-!
# Polynomial mixing of card shuffles

A short signed word with zero exponent sum gives a horizontal move in
a cyclic time extension of the walk. A criterion robust under discarding
a small mass of moves is both necessary and sufficient for polynomial
mixing. The card applications use ordinary diameters and parity or a
movable swap.
-/

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShuffleCriterion

variable {G : Type} [Group G]

/-- A signed expression in A. The indices are the product, the exponent sum
and the number of letters. Both multiplication and inversion are allowed. -/
inductive Word (A : Set G) : G → ℤ → ℕ → Prop
  | empty : Word A 1 0 0
  | letter (g : G) (h : g ∈ A) : Word A g 1 1
  | inv {g z n} : Word A g z n → Word A g⁻¹ (-z) n
  | mul {g h z w n m} : Word A g z n → Word A h w m → Word A (g * h) (z + w) (n + m)

variable [Fintype G]

structure Law (G : Type) [Fintype G] where
  p : G → ℝ
  pos : ∀ g, 0 ≤ p g
  total : ∑ g, p g = 1

/-- The excluded increments have total probability strictly below η. -/
def Large (P : Law G) (η : ℝ) (A : Set G) : Prop :=
  (∑ g, if g ∈ A then (0 : ℝ) else P.p g) < η

/-- Every element has a short expression with equally many positive and
negative letters after any allowed deletion of increments. -/
def Robust (P : Law G) (η : ℝ) (L : ℕ) : Prop :=
  ∀ A : Set G, Large P η A → ∀ g : G, ∃ k ≤ L, Word A g 0 k

def step (P : Law G) (f : G → ℝ) (x : G) : ℝ := ∑ g, P.p g * f (x * g⁻¹)

def run (P : Law G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | t + 1 => step P (run P f t)

def walk (P : Law G) (t : ℕ) : G → ℝ := run P (fun g => if g = 1 then 1 else 0) t

def tv (f : G → ℝ) : ℝ :=
  (∑ x, |f x - (Fintype.card G : ℝ)⁻¹|) / 2

def energy (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

/-- A segment of the evolution with one extra slice equal to zero. -/
def track (P : Law G) (f : G → ℝ) (T : ℕ) (i : Fin (T + 1)) : G → ℝ :=
  if i.val = T then 0 else run P f i.val

/-- Squared displacement under a right translation and a cyclic time shift. -/
def cost {T : ℕ} (F : Fin (T + 1) → G → ℝ) (g : G) (z : ℤ) : ℝ :=
  ∑ i, ∑ x, (F i (x * g⁻¹) - F (i + (z : Fin (T + 1))) x) ^ 2

abbrev Deck (n : ℕ) := Equiv.Perm (Fin n)

def Diameter {H : Type} [Group H] (A : Set H) (D : ℕ) : Prop :=
  ∀ g : H, ∃ w : List H, (∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) ∧ w.length ≤ D ∧ w.prod = g

def Both {n : ℕ} (A : Set (Deck n)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, Equiv.Perm.sign (x * y⁻¹) = -1

/-- Two increments differ by a swap whose sites can be moved to any
ordered pair by short expressions in the retained increments. -/
def Spread {n : ℕ} (A : Set (Deck n)) (D : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ a b : Fin n, a ≠ b ∧ x * y⁻¹ = Equiv.swap a b ∧
    ∀ i j : Fin n, i ≠ j → ∃ g : Deck n, ∃ z : ℤ, ∃ k ≤ D,
      Word A g z k ∧ g a = i ∧ g b = j

end ShuffleCriterion
-- END SHARED DEFINITIONS

open ShuffleCriterion

namespace ShuffleCriterionChallenge

theorem propagation {G : Type} [Group G] [Fintype G] (T : ℕ)
    (F : Fin (T + 1) → G → ℝ) (A : Set G) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ g ∈ A, cost F g 1 ≤ C) (g : G) (z : ℤ) (k : ℕ) (hw : Word A g z k) :
    cost F g z ≤ (k : ℝ) ^ 2 * C := by sorry

theorem variance {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ) :
    (∑ g, P.p g * ∑ x, (f (x * g⁻¹) - step P f x) ^ 2) =
      energy f - energy (step P f) := by sorry

theorem cylinder {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ)
    (T : ℕ) (hT : 0 < T) :
    (∑ g, P.p g * cost (track P f T) g 1) = 2 * energy f := by sorry

theorem contraction {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hr : Robust P η L) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    energy (run P f T) ≤ energy f / 4 := by sorry

theorem mixing {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T b : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hb : 16 * Fintype.card G ≤ 4 ^ b) (hr : Robust P η L) :
    tv (walk P (b * T)) ≤ 1 / 8 := by sorry

theorem necessary {G : Type} [Group G] [Fintype G] (P : Law G) (t : ℕ)
    (ht : 0 < t) (hm : tv (walk P t) ≤ 1 / 4) :
    Robust P (1 / (4 * (t : ℝ))) (2 * t) := by sorry

theorem cards (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Diameter A D ∧ Both A) :
    Robust P η (4 * n * D + 2) := by sorry

theorem localSwap (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Spread A D) :
    Robust P η ((2 * D + 2) * n) := by sorry

end ShuffleCriterionChallenge
