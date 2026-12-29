module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace WideFlow

def edge {V : Type} (X : V → Bool) (e : V × V) : ℤ :=
  if X e.1 = X e.2 then 0 else 1

def cut {V : Type} (E : Finset (V × V)) (X : V → Bool) : ℤ :=
  ∑ e ∈ E, edge X e

def switch {V : Type} [DecidableEq V] (X : V → Bool) (C : Finset V) : V → Bool :=
  fun v => if v ∈ C then !(X v) else X v

def boundary {V : Type} [DecidableEq V] (C : Finset V) (e : V × V) : ℤ :=
  if (e.1 ∈ C ↔ e.2 ∈ C) then 0 else 1

def closedError {V : Type} (A Y : V → Bool) (C : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ C → Y e.1 ≠ A e.1) ∧ (e.2 ∈ C → Y e.2 ≠ A e.2) ∧
  (e.1 ∈ C → e.2 ∉ C → Y e.2 = A e.2) ∧
  (e.2 ∈ C → e.1 ∉ C → Y e.1 = A e.1)

def stable {V : Type} [DecidableEq V] (E : Finset (V × V)) (Y : V → Bool) : Prop :=
  ∀ C, 4 * (cut E Y - cut E (switch Y C)) ≤ (C.card : ℤ)

def masks {V : Type} (R : V → V → Prop) (P : Finset V) (X : Finset V) :=
  ∀ v ∈ X, ∀ w ∈ P, R v w → w ∈ X

end WideFlow
-- END SHARED DEFINITIONS

open WideFlow
open scoped Classical

namespace WideFlowChallenge

theorem deficit (d s e t : ℤ) (he : 10*e ≤ 11*s) (hd : 4 ≤ d)
    (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2 - 1)*s) :
    2*(d*s-2*e-2*t) ≥ s := by sorry

theorem cubic (s e t : ℤ) (he : 10*e ≤ 11*s)
    (hs : 0 ≤ s) (ht : 3*t ≤ s) :
    10*(3*s-2*e-2*t) ≥ s := by sorry

theorem transfer (allPlant goodPlant badPlant total bad : ℝ)
    (hp : 0 < allPlant) (hg : 0 < goodPlant) (hb : 0 ≤ bad)
    (ht : goodPlant ≤ total) (hi : bad ≤ badPlant) :
    bad / total ≤ (badPlant / allPlant) / (goodPlant / allPlant) := by sorry

theorem crossed (s u t : ℤ) (ht : s ≤ 4*t) :
    s ≤ 8*(max t (2*u) - u) := by sorry

theorem motion (c m : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, 4*c (i+1) + m i ≤ 4*c i) :
    4*c k + ∑ i ∈ range k, m i ≤ 4*c 0 := by sorry

theorem edgeChange {V : Type} [DecidableEq V] (A Y : V → Bool)
    (C : Finset V) (e : V × V) (h : closedError A Y C e) :
    edge Y e - edge (switch Y C) e = boundary C e * (1 - 2*edge A e) := by sorry

theorem gain {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (h : ∀ e ∈ E, closedError A Y C e) :
    cut E Y - cut E (switch Y C) =
      ∑ e ∈ E, boundary C e * (1 - 2*edge A e) := by sorry

theorem marks {V : Type} [DecidableEq V] (E : Finset (V × V))
    (A Y : V → Bool) (C : Finset V) (e t : ℤ) (hy : stable E Y)
    (h : ∀ z ∈ E, closedError A Y C z)
    (hb : 3*(C.card : ℤ) - 2*e - 2*t ≤
      ∑ z ∈ E, boundary C z * (1 - 2*edge A z))
    (he : 10*e ≤ 11*(C.card : ℤ)) :
    (C.card : ℤ) ≤ 4*t := by sorry

theorem hiddenTree (s d b other : ℤ)
    (h : other ≤ b - (d*s-2*(s-1)) + (d-2)*s) : other < b := by sorry

theorem isolation {V : Type} [DecidableEq V] (R : V → V → Prop)
    (F T X U : Finset V)
    (hhost : masks R F T)
    (htouch : ∀ x ∈ X, ∀ y ∈ F, R x y → y ∈ T)
    (hcolor : ∀ x ∈ X ∪ T, ∀ y ∈ U, R x y → y ∈ X) :
    masks R (F ∪ U) (X ∪ T) := by sorry

theorem rounding (b d h k c out : ℤ) (hd : 0 ≤ d)
    (hc : c ≤ b+d*h) (hk : -h ≤ k ∧ k ≤ h)
    (ho : out ≤ c + d*|k|) : out ≤ b + 2*d*h := by sorry

end WideFlowChallenge
