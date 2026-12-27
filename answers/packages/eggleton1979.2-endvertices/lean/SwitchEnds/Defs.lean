module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Pi.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SwitchEnds

variable {D V : Type}

/-- Pair all ends by a fixed-point-free involution. -/
def Pairing (p : D → D) : Prop := Function.Involutive p ∧ ∀ x, p x ≠ x

/-- Exchange the partners of two ends. Conjugation also covers a trivial switch. -/
def flipEnds (p : D → D) (a b : D) : D → D :=
  fun x => Equiv.swap a b (p (Equiv.swap a b x))

/-- Isomorphism respecting the vertex of each end up to relabelling. -/
def Iso (o : D → V) (p q : D → D) : Prop :=
  ∃ (f : Equiv.Perm D) (g : Equiv.Perm V),
    (∀ x, o (f x) = g (o x)) ∧ ∀ x, q (f x) = f (p x)

/-- A step on representatives can also change the labelling. -/
def Step (o : D → V) (p q : D → D) : Prop :=
  Iso o p q ∨ ∃ a b, q = flipEnds p a b

def Reach (o : D → V) := Relation.ReflTransGen (Step o)

/-- Agreement off a finite set of ends. -/
def Local (p q : D → D) : Prop :=
  ∃ s : Finset D, ∀ x ∉ s, p x = q x

/-- Exactly one isomorphism class of nontrivial switch outcomes. -/
def Endvertex (o : D → V) (p : D → D) : Prop :=
  ∃ a b, ¬ Iso o p (flipEnds p a b) ∧
    ∀ i j, Iso o p (flipEnds p i j) ∨ Iso o (flipEnds p a b) (flipEnds p i j)

variable {I A : Type}

/-- Counts of the affected types of finite multiplicity on each side. -/
structure Rule (I : Type) where
  take : I → ℕ
  give : I → ℕ

def Fits (a : Rule I) (n : I → ℕ) : Prop := ∀ i, a.take i ≤ n i

def target (a : Rule I) (n : I → ℕ) : I → ℕ :=
  fun i => n i - a.take i + a.give i

def change (a : Rule I) : I → ℤ :=
  fun i => (a.give i : ℤ) - a.take i

/-- The projected graph discards replacements preserving every count. -/
def Neighbor (R : A → Rule I) (n m : I → ℕ) : Prop :=
  n ≠ m ∧ ∃ a, Fits (R a) n ∧ target (R a) n = m

def Effects (R : A → Rule I) (n : I → ℕ) : Set (I → ℤ) :=
  {v | v ≠ 0 ∧ ∃ a, Fits (R a) n ∧ change (R a) = v}

/-- Truncation of counts at a threshold. -/
def clip (t : ℕ) (n : I → ℕ) : I → ℕ := fun i => min (n i) t

def Bounded (R : A → Rule I) : Prop := ∀ a i, (R a).take i ≤ 2

/-- A word of enabled rules, including rules with zero projected change. -/
def Run (R : A → Rule I) : List A → (I → ℕ) → (I → ℕ) → Prop
  | [], n, m => n = m
  | a :: w, n, m => Fits (R a) n ∧ Run R w (target (R a) n) m

/-- Total signed change recorded by a word. -/
def net (R : A → Rule I) : List A → I → ℤ
  | [] => 0
  | a :: w => change (R a) + net R w

end SwitchEnds
-- END SHARED DEFINITIONS
