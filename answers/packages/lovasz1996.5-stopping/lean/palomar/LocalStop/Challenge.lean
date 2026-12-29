module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LocalStop

variable {V : Type}

def rare (p q δ : ℝ) : ℝ := ((1 - δ/2)*p/q - (1-δ))/δ

def centered (f : ℝ) : ℝ := (f-1/2)/(1-2*(1/8))

def rest (M : V → V → ℝ) (x y : V) : ℝ :=
  8*M x y - if x=y then 7 else 0

def pathBias (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1-2/d
  | n+2 => ((d-2)*pathBias d (n+1) - pathBias d n)/(d-1)

end LocalStop
-- END SHARED DEFINITIONS

open LocalStop
open scoped Classical

namespace LocalStopChallenge

theorem contract (V : Type) [Fintype V] (P : V → V → ℝ) (π u : V → ℝ)
    (hc : ∀ x, ∑ y, |P x y - π y| ≤ 1/2) (hu : ∑ x, u x = 0) :
    ∑ y, |∑ x, u x * P x y| ≤ (∑ x, |u x|)/2 := by sorry

theorem accept (p q δ : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hl : (1-δ/8)*p ≤ q) (hu : q ≤ (1+δ/8)*p) :
    1/4 ≤ rare p q δ ∧ rare p q δ ≤ 3/4 ∧
    q*((1-δ)+δ*rare p q δ) = (1-δ/2)*p := by sorry

theorem renewal (V : Type) [Fintype V] (R : V → V → ℝ) (F : ℕ → V → ℝ) (p a : ℝ)
    (hr : ∀ x, ∑ y, R x y = 1-a) (hz : ∀ x, F 0 x = 0)
    (hs : ∀ n x, F (n+1) x = a*p + ∑ y, R x y * F n y) (n : ℕ) (x : V) :
    F n x = (1-(1-a)^n)*p := by sorry

theorem channel (V : Type) [Fintype V] (M : V → V → ℝ) (f G : V → ℝ)
    (hm : ∀ x y, 0 ≤ M x y) (hs : ∀ x, ∑ y, M x y = 1)
    (hd : ∀ x, 7/8 ≤ M x x) (hf : ∀ x, 1/4 ≤ f x ∧ f x ≤ 3/4)
    (hg : ∀ x, G x = 6/7 * centered (f x) - 1/7 * ∑ y, rest M x y * G y)
    (x : V) :
    (∀ y, 0 ≤ rest M x y) ∧ (∑ y, rest M x y = 1) ∧
    |centered (f x)| ≤ 1/2 ∧ ∑ y, M x y * (1/2 + G y) = f x := by sorry

theorem twoModes (N a c r : ℝ) (hn : 0 < N) (ha : |a| ≤ 1/4)
    (hr : |r| ≤ 1/(4*N)) (hc : c = (1+a)/N + r) : 1/(2*N) ≤ c := by sorry

theorem path (d : ℝ) (hd : 8 ≤ d) (n : ℕ) :
    (1-4/d)^n ≤ pathBias d n ∧
    (1-4/d)*pathBias d n ≤ pathBias d (n+1) := by sorry

theorem budget (V : Type) [Fintype V] (w : V → ℝ) (k : V → ℕ)
    (d ε t : ℝ) (L : ℕ) (hd : 8 ≤ d) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i * pathBias d (k i) ≤ ε)
    (ht : 1 - t - ε ≤ ∑ i, if k i ≤ L then w i else 0)
    (he : 4*ε ≤ (1-4/d)^L) : 1/2 ≤ t := by sorry

end LocalStopChallenge
