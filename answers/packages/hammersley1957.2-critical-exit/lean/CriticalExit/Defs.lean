module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace CriticalExit

noncomputable section
open scoped Classical

/-- Each physical bond has one open bit. The flag permits reverse traversal. -/
structure Bond (V : Type*) where
  tail : V
  head : V
  back : Bool

def Bond.allows {V : Type*} (e : Bond V) (u v : V) : Prop :=
  (e.tail = u ∧ e.head = v) ∨ (e.back = true ∧ e.tail = v ∧ e.head = u)

variable {V I : Type*}

/-- Walks may end outside the permitted set of starting points. -/
inductive Wet (g : I → Bond V) (o : Finset I) (B : Finset V) (x : V) : V → Prop
  | start : Wet g o B x x
  | step {u v : V} {i : I} (path : Wet g o B x u) (hu : u ∈ B) (hi : i ∈ o)
      (arc : (g i).allows u v) : Wet g o B x v

def core (g : I → Bond V) (o : Finset I) (B : Finset V) (x : V) : Finset V :=
  B.filter (Wet g o B x)

def spans (g : I → Bond V) (C : Finset V) (x : V) (o : Finset I) : Prop :=
  x ∈ C ∧ ∀ v ∈ C, Wet g o C x v

def crosses (e : Bond V) (C T : Finset V) : Prop :=
  ∃ u ∈ C, ∃ v ∈ T, v ∉ C ∧ e.allows u v

def cut (g : I → Bond V) (s : Finset I) (C T : Finset V) : Finset I :=
  s.filter (fun i => crosses (g i) C T)

/-- Probability mass and event probabilities on finite bond sets. -/
def mass (p : ℝ) (s o : Finset I) : ℝ := ∏ i ∈ s, if i ∈ o then p else 1-p

def prob (p : ℝ) (s : Finset I) (A : Finset I → Prop) : ℝ :=
  ∑ o ∈ s.powerset, if A o then mass p s o else 0

def closed (g : I → Bond V) (s : Finset I) (p : ℝ) (C T : Finset V) : ℝ :=
  if C ⊆ T then (1-p) ^ #(cut g s C T) else 0

def miss (g : I → Bond V) (s : Finset I) (p : ℝ) (B Y : Finset V) (x : V) : ℝ :=
  prob p s (fun o => ∀ y ∈ Y, ¬Wet g o B x y)

def exits (g : I → Bond V) (s : Finset I) (p : ℝ) (B Y : Finset V) (x : V) : ℝ :=
  ∑ y ∈ Y, prob p s (fun o => Wet g o B x y)

/-- A linear combination of columns depends only on finite cuts. -/
def price (K : Finset V → Finset V → ℝ) (B : Finset V)
    (a : Finset V → ℝ) (C : Finset V) : ℝ :=
  ∑ T ∈ B.powerset, K C T * a T

def bill (B : Finset V) (a : Finset V → ℝ) (x : V) : ℝ :=
  ∑ T ∈ B.powerset, if x ∈ T then a T else 0

def demand (K : Finset V → Finset V → ℝ) (B Y C : Finset V) : ℝ :=
  ∑ y ∈ Y, (K C B - K C (insert y B))

end
end CriticalExit
