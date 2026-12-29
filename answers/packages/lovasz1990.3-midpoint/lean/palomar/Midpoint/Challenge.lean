module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Midpoint

variable {X I : Type}

abbrev Dir (I : Type) := I × Bool

def shift (x : I → ℤ) (e : Dir I) (s : ℕ) (i : I) :=
  x i + if i = e.1 then (if e.2 then (s : ℤ) else -(s : ℤ)) else 0

def Rule (a : X → I → ℤ) (u : X → Dir I → X) :=
  Function.Injective a ∧ ∀ x e, ∃ s : ℕ,
    a (u x e) = shift (a x) e s ∧ (∃ z, a z = shift (a x) e (2*s)) ∧
    ∀ t : ℕ, (∃ z, a z = shift (a x) e (2*t)) → t ≤ s

def active (u : X → Dir I → X) (x : X) := ∃ e, u x e ≠ x

def count [Fintype I] (u : X → Dir I → X) (x z : X) :=
  (univ.filter fun e => u x e = z).card

def traffic [Fintype I] [Fintype X] (u : X → Dir I → X) (h : ℕ)
    (p : X → ℕ) (z : X) := h * p z + ∑ x, count u x z * p x

def Flat [Fintype I] [Fintype X] (u : X → Dir I → X) (h : ℕ) :=
  ∀ z, traffic u h (fun _ => 1) z = h + Fintype.card (Dir I)

def cone (L : ℕ) (x : I → ℕ) :=
  (∀ i, x i ≤ 2*L) ∧ ∀ i j, x i ≤ 2*x j + 1

def descent (L : ℕ) (x y : I → ℕ) :=
  cone L y ∧ ∃ i, x i = y i + 1 ∧ ∀ j, j ≠ i → x j = y j

def adjacent (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(3*p 0+p 1)/4, (p 0+2*p 1+p 2)/4, (p 1+3*p 2)/4]

def inward (r : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1-r/2)*p 0, p 1 + r/2*(p 0+p 2), (1-r/2)*p 2]

def mode (a b : ℝ) (t : ℕ) : Fin 3 → ℝ :=
  ![1/3 + a*(3/4)^t + b*(1/4)^t, 1/3 - 2*b*(1/4)^t, 1/3 - a*(3/4)^t + b*(1/4)^t]

def digit (q x b : ℕ) := (x+q*b)/2

def chain (q x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | t+1, b => digit q (chain q x t (b % (2^t))) (b / (2^t))

def bins (q x N j : ℕ) :=
  ((range N).filter fun b => (x+q*b)/N = j).card

def cuts (q x N j : ℕ) := (N*j + (q-1-x))/q

end Midpoint
-- END SHARED DEFINITIONS

open Midpoint
open scoped Classical

namespace MidpointChallenge

theorem exposed {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, active u v ∧ ∀ x e, u x e = v → x = v := by sorry

theorem attrition {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, count u v v < Fintype.card (Dir I) ∧
      ∀ h t (p : X → ℕ), (traffic u h)^[t] p v = (h + count u v v)^t * p v := by sorry

theorem stationary {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X} (hr : Rule a u) (h : ℕ) :
    Flat u h ↔ ∀ x e, u x e = x := by sorry

theorem apex {I : Type} [Nontrivial I] {L : ℕ} {x y z : I → ℕ}
    (hz : cone L z) (e : I) (h : ∀ j, j ≠ e → z j = x j)
    (mid : ∀ j, 2*y j = x j + z j) :
    y = 0 ↔ x = 0 := by sorry

theorem joins {I : Type} [Fintype I] {L : ℕ} (x : I → ℕ) (h : cone L x) :
    Relation.ReflTransGen (descent L) x 0 := by sorry

theorem sandwich {I : Type} {L : ℕ} (x : I → ℕ)
    (lo : ∀ i, 2*L ≤ 3*x i) (hi : ∀ i, 3*x i ≤ 4*L) :
    cone L x := by sorry

theorem trap (r : ℝ) (t : ℕ) :
    (inward r)^[t] ![0,1,0] = ![0,1,0] := by sorry

theorem reference (a b : ℝ) (t : ℕ) :
    adjacent^[t] (mode a b 0) = mode a b t := by sorry

theorem rounding (q x : ℕ) (hx : x < q) :
    ((x+1)-(x+1)/2 = 1+digit q x 0) ∧
    ((x+1)+(q-x)/2 = 1+digit q x 1) ∧
    (x-(x+1)/2 = digit q x 0) ∧
    (x+(q-x)/2 = digit q x 1) ∧
    digit q x 0 < q ∧ digit q x 1 < q := by sorry

theorem coding (q x t b : ℕ) (hb : b < 2^t) :
    chain q x t b = (x+q*b)/(2^t) := by sorry

theorem fibres (q j c : ℕ) (hj : j < q) (hc : c < 2) :
    ∃! z : ℕ × ℕ, z.1 < q ∧ z.2 < 2 ∧
      digit q z.1 z.2 = j ∧ (z.1 + q*z.2) % 2 = c := by sorry

theorem tally (q x N j : ℕ) (hx : x < q) (hN : 0 < N) (hj : j < q) :
    cuts q x N (j+1) = cuts q x N j + bins q x N j ∧
      (bins q x N j = N/q ∨ bins q x N j = N/q+1) := by sorry

theorem profile (q x N : ℕ) (hx : x < q) (hN : 0 < N) :
    (∑ j ∈ range q, |(q : ℤ) * bins q x N j - N|) =
      (2 : ℤ) * (N % q : ℕ) * ((q : ℤ) - (N % q : ℕ)) := by sorry

theorem lastBin (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    bins q (q-1) N (q-1) = N/q + if N % q = 0 then 0 else 1 := by sorry

theorem endpointChange (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    let c : ℤ := bins q (q-1) N (q-1)
    (q : ℤ) + |(q : ℤ) * (c-1) - N| - |(q : ℤ) * c - N| =
      if N % q = 0 then 2 * (q : ℤ) else 2 * ((N % q : ℕ) : ℤ) := by sorry

end MidpointChallenge
