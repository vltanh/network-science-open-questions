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
namespace TerminalFlow

def residual {E : Type} (C : Finset E) (f : E → ℤ) : ℤ :=
  ∑ e ∈ C, (1 - f e)

def openArcs {E : Type} (C : Finset E) (f : E → ℤ) :=
  C.filter fun e => f e < 1

def decisions (r : ℕ) (votes : Finset ℕ) : Prop :=
  r ≤ votes.card

end TerminalFlow
-- END SHARED DEFINITIONS

open TerminalFlow
open scoped Classical

namespace TerminalFlowChallenge

theorem cubic (s e t : ℤ) (hs : 0 ≤ s) (he : 200*e ≤ 201*s)
    (ht : 3*t ≤ s) : s ≤ 10*(3*s-2*e-2*t) := by sorry

theorem higher (d s e t : ℤ) (hd : 4 ≤ d) (hs : 0 ≤ s)
    (he : 200*e ≤ 201*s) (ht : 2*t ≤ ((d+1)/2-1)*s) :
    s ≤ 10*(d*s-2*e-2*t) := by sorry

theorem localSaving (s x g k : ℤ) (hs : 0 ≤ s) (hx : 200*x ≤ 3*s)
    (hg : s ≤ 10*g) (hk : g-2*x ≤ k) : s ≤ 20*k := by sorry

theorem geometric (k : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (h : ∀ i, k (i+1) ≤ (1-δ)*k i) :
    δ*(∑ i ∈ range n, k i) + k n ≤ k 0 := by sorry

theorem uniformCore (c m old new : ℤ) (hc : m < c)
    (h : new ≤ old - c + m) : new < old := by sorry

theorem residualSum {E : Type} (C : Finset E) (f : E → ℤ) :
    residual C f = (C.card : ℤ) - ∑ e ∈ C, f e := by sorry

theorem residualCount {E : Type} (C : Finset E) (f : E → ℤ)
    (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1) :
    residual C f ≤ 2*((openArcs C f).card : ℤ) := by sorry

theorem growth {E : Type} (C : Finset E) (f : E → ℤ)
    (m g : ℤ) (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1)
    (hm : ∑ e ∈ C, f e ≤ m) (hg : m + g ≤ (C.card : ℤ)) :
    g ≤ 2*((openArcs C f).card : ℤ) := by sorry

theorem phases (a : ℕ → ℤ) (k : ℕ) (l u : ℤ)
    (hl : l ≤ a 0) (hu : a k ≤ u)
    (hi : ∀ i, i < k → a i < a (i+1)) : (k : ℤ)+l ≤ u := by sorry

theorem detour (D W x y z : ℝ)
    (hD : 0 < D) (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (hy : y ≥ D-W) (hz : z ≥ D-W) : 2*(D+W) < x+y+z := by sorry

theorem segment (D W x y : ℝ)
    (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (h : x+y ≤ 2*(D+W)) : 20*y ≤ 23*D := by sorry

theorem majority (r : ℕ) (P B V : Finset ℕ) (truth : Prop)
    (hr : 0 < r) (hp : P.card = 2*r-1) (hb : B.card < r)
    (hv : V ⊆ P) (h : ∀ i ∈ P, i ∉ B → (i ∈ V ↔ truth)) :
    decisions r V ↔ truth := by sorry

end TerminalFlowChallenge
