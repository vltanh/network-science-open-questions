module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ActorMerge

variable {I X : Type}

def joint [Fintype I] (p : I → X → ℝ) (x : I → X) := ∏ i, p i (x i)

def flipSet (r : I → Equiv.Perm X) (b : I → Bool) (x : I → X) (i : I) :=
  if b i then r i (x i) else x i

def signMass [Fintype I] (u v : I → ℝ) (b : I → Bool) :=
  ∏ i, if b i then u i else v i

def heads [Fintype I] (b : I → Bool) :=
  (univ.filter fun i => b i = true).card

def weight [Fintype X] (p : X → ℝ) (E : Finset X) := ∑ x ∈ E, p x

def tail [Fintype X] (p : X → ℝ) (T : X → ℤ) (s : Finset X) (x : X) :=
  weight p (s.filter fun y => T x ≤ T y)

def cell [Fintype X] (g : X → I) (i : I) := univ.filter fun x => g x = i

def fail [Fintype X] (p : X → ℝ) (T : X → ℤ) (g : X → I) (q : ℝ) :=
  univ.filter fun x => tail p T (cell g (g x)) x < q * weight p (cell g (g x))

def profiles (s : Bool × Bool) (x y : ℝ) : ℝ :=
  (if s.1 then x else 0) + (if s.2 then y else 0)

def shared (s : Bool × Bool) (ai bi aj bj : ℝ) : ℝ :=
  profiles s ai bi + profiles s.swap aj bj

def Strip (z : I → ℝ) (t : I → ℝ) := ∀ i, t i < z i

end ActorMerge
-- END SHARED DEFINITIONS

open ActorMerge
open scoped Classical

namespace ActorMergeChallenge

theorem swaps {I X : Type} [Fintype I] [Fintype X] (p : I → X → ℝ)
    (r : I → Equiv.Perm X) (hp : ∀ i, ∑ x, p i x = 1) :
    ((∀ x, joint p x = joint p (fun i => r i (x i))) ↔
      (∀ i z, p i z = p i (r i z))) ∧
    ((∀ i z, p i z = p i (r i z)) ↔ (∀ b x, joint p x = joint p (flipSet r b x))) := by sorry

theorem pairing {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∀ s t, p s * q t = p t * q s) ↔ p = q := by sorry

theorem tilt {X : Type} (p q f : X → ℝ) (c : ℝ)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) (s t : X) :
    p s * q t = Real.exp (f s - f t) * (p t * q s) := by sorry

theorem support {X : Type} [Fintype X] (p q f : X → ℝ) (c : ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) :
    p = q ↔ ∀ s t, q s ≠ 0 → q t ≠ 0 → f s = f t := by sorry

theorem reversal {X : Type} (p h f : X → ℝ) (r : Equiv.Perm X)
    (hh : ∀ x, h x = h (r x)) (hp : ∀ x, p x = h x * Real.exp (f x)) (s : X) :
    p s = Real.exp (f s - f (r s)) * p (r s) := by sorry

theorem diagonal (s : Bool × Bool) (ai bi aj bj : ℝ) :
    shared s ai bi aj bj - shared s.swap ai bi aj bj =
    profiles s (ai-aj) (bi-bj) - profiles s.swap (ai-aj) (bi-bj) := by sorry

theorem signLaw {I : Type} [Fintype I] (u v : I → ℝ)
    (h : ∀ i, 0 < u i + v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) =
    signMass (fun i => u i / (u i + v i)) (fun i => v i / (u i + v i)) b := by sorry

theorem commonOdds {I : Type} [Fintype I] (u v : I → ℝ) {z : ℝ}
    (hz : 0 < z) (hv : ∀ i, 0 < v i) (h : ∀ i, u i = z * v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) = z ^ heads b / (1+z) ^ Fintype.card I := by sorry

theorem rank {X : Type} [Fintype X] (p : X → ℝ) (T : X → ℤ) (s : Finset X)
    {q : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (s.filter fun x => tail p T s x < q * weight p s) ≤ q * weight p s := by sorry

theorem conditional {I X : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (T : X → ℤ) (g : X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (fail p T g q) ≤ q * weight p univ := by sorry

theorem simultaneous {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (p : X → ℝ) (T : J → X → ℤ) (g : J → X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (h : weight p univ = 1) (hq : 0 ≤ q) :
    weight p (univ.biUnion fun j => fail p (T j) (g j) q) ≤ Fintype.card J * q := by sorry

theorem monotone {X : Type} [Fintype X] (K : X → ℕ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (k : ℕ) :
    (∑ x ∈ univ.filter (fun x => k ≤ K x), r ^ K x) * (∑ x, s ^ K x) ≤
      (∑ x ∈ univ.filter (fun x => k ≤ K x), s ^ K x) * (∑ x, r ^ K x) := by sorry

theorem grid (L H : ℝ → ℝ) (x q : ℝ)
    (hl : Antitone L) (hh : Monotone H) (lo : q ≤ L x) (hi : q ≤ H x) :
    (∀ z, H z < q → z < x) ∧ (∀ z, L z < q → x < z) := by sorry

theorem recession {I : Type} (x v t : I → ℝ) (h : Strip x t) :
    (∀ a : ℝ, 0 ≤ a → Strip (fun i => x i + a * v i) t) ↔ ∀ i, 0 ≤ v i := by sorry

end ActorMergeChallenge
