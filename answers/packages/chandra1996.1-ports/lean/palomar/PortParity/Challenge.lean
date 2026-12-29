module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PortParity

abbrev Bit := ZMod 2

def atHit {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (x : E → Bit) (s : Bit) (i : ℕ) := s + A i x + δ i

def evades {E : Type} (A : ℕ → (E → Bit) → Bit) (δ : ℕ → Bit) (t : ℕ) :=
  ∃ (x : E → Bit) (s : Bit), ∀ i ≤ t, atHit A δ x s i = 1

def char (z : Bit) : ℚ := if z = 0 then 1 else -1

def dot {E : Type} [Fintype E] (x y : E → Bit) : Bit := ∑ e, x e * y e

end PortParity
-- END SHARED DEFINITIONS

open PortParity
open scoped Classical

namespace PortParityChallenge

theorem portPair (s x : Bit) : s + x ≠ s + (x + 1) := by sorry

theorem consecutive {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    evades A δ t ↔ ∃ x, L x = b := by sorry

theorem witness {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    ¬ evades A δ t ↔ ∃ f : (Fin t → Bit) →ₗ[Bit] Bit, f.comp L = 0 ∧ f b = 1 := by sorry

theorem xor (x y : Bit) : char (x+y) = char x * char y := by sorry

theorem orthogonal {E : Type} [Fintype E] (x : E → Bit) :
    (∑ y : E → Bit, char (dot x y)) =
      if x = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by sorry

theorem signProduct {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) (y : E → Bit) :
    char (dot (∑ i ∈ s, X i) y) = ∏ i ∈ s, char (dot (X i) y) := by sorry

theorem transform {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) :
    (∑ y : E → Bit, ∏ i ∈ s, char (dot (X i) y)) =
      if ∑ i ∈ s, X i = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by sorry

theorem subsetSum (h : ℚ) (s : Finset ℕ) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) = (1+h)^s.card - 1 := by sorry

theorem smallMoment (h : ℚ) (n : ℕ) (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 ≤ 2*n*h := by sorry

theorem momentBound (h : ℚ) (s : Finset ℕ)
    (hh : 0 ≤ h) (hs : s.card*h ≤ 1/2) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) ≤ 2*s.card*h := by sorry

theorem quadratic (h : ℚ) (n : ℕ)
    (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 - n*h ≤ 2*(n*h)^2 := by sorry

end PortParityChallenge
