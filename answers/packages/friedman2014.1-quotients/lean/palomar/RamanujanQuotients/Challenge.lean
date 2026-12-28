module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Nonbipartite Ramanujan quotients with sparse shortest cycles

The generic statements pass from a bipartite Cayley graph to a simple
quotient by a left translation. They transfer a relative spectral
bound, count fixed points of an odd word and give algebraic tests
for the arithmetic construction. The three-square theorem is an
explicit input to the quaternion witness statement.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RamanujanQuotients

variable {G I : Type} [Group G]

/-- A bipartite labelled Cayley graph and a left involution exchanging the parts. -/
structure Fold (G I : Type) [Group G] where
  side : G → Bool
  h : G
  s : I → G
  hh : h * h = 1
  swap : ∀ x, side (h * x) = !(side x)
  cross : ∀ x i, side (x * s i) = !(side x)

/-- Representatives from one color class. -/
abbrev Part (D : Fold G I) := {x : G // D.side x = false}

/-- Take the representative of the orbit under left multiplication by h. -/
def project (D : Fold G I) (x : G) : Part D :=
  if hx : D.side x = false then ⟨x,hx⟩ else
    ⟨D.h * x, by rw [D.swap]; cases e : D.side x <;> simp_all⟩

/-- Lift a representative to a specified side. -/
def decode (D : Fold G I) (x : Part D) (b : Bool) : G :=
  if b then D.h * x.1 else x.1

/-- A labelled neighbor in the quotient. -/
def step (D : Fold G I) (x : Part D) (i : I) : Part D :=
  project D (x.1 * D.s i)

/-- Right word product in the original group. -/
def value (D : Fold G I) (w : List I) : G := (w.map D.s).prod

/-- Endpoint after reading the labels in order. -/
def walk (D : Fold G I) (x : Part D) (w : List I) : Part D :=
  w.foldl (step D) x

/-- Every point can reach every other by a labelled walk. -/
def spans (D : Fold G I) := ∀ x y : G, ∃ w : List I, x * value D w = y

/-- A real eigenfunction for the labelled adjacency sum. -/
def mode {V : Type} [Fintype I] (a : V → I → V) (f : V → ℝ) (z : ℝ) :=
  ∀ x, ∑ i, f (a x i) = z * f x

/-- Bound for adjacency eigenvectors with sum zero separately on each part. -/
def relative [Fintype G] [Fintype I] (D : Fold G I) (R : ℝ) :=
  ∀ (f : G → ℝ) (z : ℝ), f ≠ 0 →
    (∀ b : Bool, ∑ x : G, (if D.side x = b then f x else 0) = 0) →
    mode (fun x i => x * D.s i) f z → |z| ≤ R

/-- Rooted fixed points for a word. -/
abbrev roots (D : Fold G I) (w : List I) :=
  {x : Part D // walk D x w = x}

/-- Elements conjugating the word product to the involution. -/
abbrev solutions (D : Fold G I) (w : List I) :=
  {x : G // x * value D w = D.h * x}

/-- The centralizer as a finite set of group elements. -/
abbrev commuting (D : Fold G I) :=
  {x : G // x * D.h = D.h * x}

/-- The residue classes providing positive three-square candidates. -/
def suitable (m : ℕ) := m % 4 = 2 ∨ m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5

end RamanujanQuotients

open RamanujanQuotients

namespace RamanujanQuotientsChallenge

theorem pair {G I : Type} [Group G] (D : Fold G I) :
    (∀ x, decode D (project D x) (D.side x) = x) ∧
    (∀ x b, project D (decode D x b) = x ∧ D.side (decode D x b) = b) := by sorry

theorem edge {G I : Type} [Group G] (D : Fold G I) (x : Part D) (i : I) :
    (step D x i).1 = D.h * (x.1 * D.s i) ∧
    ∀ b, decode D x b * D.s i = decode D (step D x i) (!b) := by sorry

theorem simple {G I : Type} [Group G] (D : Fold G I)
    (hd : Function.Injective D.s)
    (ht : ∀ x i, x * D.s i ≠ D.h * x)
    (rev : I → I) (hr : ∀ i, D.s i * D.s (rev i) = 1) (x : Part D) :
    Function.Injective (step D x) ∧ (∀ i, step D x i ≠ x) ∧
    ∀ i, step D (step D x i) (rev i) = x := by sorry

theorem endpoint {G I : Type} [Group G] (D : Fold G I) (x : G) (w : List I) :
    walk D (project D x) w = project D (x * value D w) := by sorry

theorem connected {G I : Type} [Group G] (D : Fold G I) (hc : spans D) :
    (∀ x y : Part D, ∃ w : List I, walk D x w = y) ∧
    ¬ ∃ f : Part D → Bool, ∀ x i, f (step D x i) = !(f x) := by sorry

theorem sheet {G I : Type} [Group G] [Fintype G] (D : Fold G I) :
    Fintype.card G = 2 * Fintype.card (Part D) ∧
    ∀ (b : Bool) (f : Part D → ℝ),
      (∑ x : G, if D.side x = b then f (project D x) else 0) = ∑ x, f x := by sorry

theorem transfer {G I : Type} [Group G] [Fintype G] [Fintype I]
    (D : Fold G I) (R : ℝ) (hb : relative D R)
    (f : Part D → ℝ) (z : ℝ) (hf : f ≠ 0) (hz : ∑ x, f x = 0)
    (he : mode (step D) f z) : |z| ≤ R := by sorry

theorem closure {G I : Type} [Group G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x)) (x : G) :
    walk D (project D x) w = project D x ↔ x * value D w = D.h * x := by sorry

theorem fixedCount {G I : Type} [Group G] [Fintype G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x))
    (x : G) (hx : x * value D w = D.h * x) :
    2 * Fintype.card (roots D w) = Fintype.card (commuting D) := by sorry

theorem traceZero {K : Type} [Field K] (a b c d : K)
    (hn : ¬ (a = d ∧ b = 0 ∧ c = 0)) :
    (a^2 + b*c = c*b + d^2 ∧ a*b + b*d = 0 ∧ c*a + d*c = 0) ↔ a+d = 0 := by sorry

theorem candidate (P Q : ℕ) (hp : P % 4 = 1) (hq : Q % 8 = 1)
    (hl : 9*Q < P) :
    ∃ r m : ℕ, (r = 1 ∨ r = 3) ∧ 0 < m ∧ P = r^2 * Q + 4*m ∧ suitable m := by sorry

theorem admissible (m : ℕ) (hm : suitable m) :
    ∀ a b : ℕ, m ≠ 4^a * (8*b+7) := by sorry

theorem witness (P q p : ℕ) (hp : P % 4 = 1) (hq : q^2 % 8 = 1)
    (hl : 9*q^2 < P) (hprime : Nat.Prime p) (hlarge : 5 ≤ p) (hne : ¬p ∣ q)
    (hleg : ∀ m : ℕ, 0 < m → (∀ a b : ℕ, m ≠ 4^a * (8*b+7)) →
      ∃ x y z : ℕ, m = x^2 + y^2 + z^2) :
    ∃ r x y z : ℕ, (r = 1 ∨ r = 3) ∧ ¬p ∣ r*q ∧
      P = (r*q)^2 + (2*x)^2 + (2*y)^2 + (2*z)^2 := by sorry

end RamanujanQuotientsChallenge
