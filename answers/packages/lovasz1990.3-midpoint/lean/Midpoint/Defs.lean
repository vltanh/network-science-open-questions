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
