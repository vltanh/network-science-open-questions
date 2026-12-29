module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Forecast

def mass (a : ℕ → ℝ) (m n : ℕ) : ℝ := ∑ j ∈ range n, a (m+j)

def envelope (r : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 + a 0
  | n+1 => r * envelope r a n + a (n+1)

def drops (b : ℕ → ℝ) (i : ℕ) := b i - b (i+1)

def separated (f x y : ℝ) : ℝ := if f/4 ≤ |x-y| then 1 else 0

def paired (a b c d : ℝ) :=
  (max (a+c) (b+d) + max (a+d) (b+c)) / 2

def before {V : Type} [Fintype V] (w x y : V → ℝ) :=
  2 * ∑ i, w i * max (x i) (y i)

def afterPair {V : Type} [Fintype V] (w x y : V → ℝ) :=
  ∑ i, ∑ j, w i * w j * paired (x i) (y i) (x j) (y j)

def residual {V : Type} [Fintype V] (w z : V → ℝ) := ∑ i, w i * (z i)^2

def influence {V : Type} [Fintype V] (w u : V → ℝ) :=
  ∑ i, w i / (1+(u i)^2)

end Forecast
-- END SHARED DEFINITIONS

open Forecast
open scoped Classical

namespace ForecastChallenge

theorem blockBound (r : ℝ) (b s t : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i) (m : ℕ) :
    s m ≤ 6 * envelope r b m := by sorry

theorem maxGap (f a b c d : ℝ) (hf : 0 ≤ f) :
    f/8 * separated f a b * separated f c d ≤ max a b + max c d - paired a b c d := by sorry

theorem pairCost (I : Type) [Fintype I] (w x y : I → ℝ) (f : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : 0 ≤ f)
    (hs : 1/2 ≤ ∑ i, w i * separated f (x i) (y i)) :
    f ≤ 32 * (before w x y - afterPair w x y) := by sorry

theorem tailBound (r : ℝ) (b s t f g : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs0 : s 0 ≤ 1) (ht0 : t 0 ≤ b 0)
    (hsn : ∀ i, 2*(s (i+1))^2 ≤ (s i)^2 + s i * t i)
    (htn : ∀ i, 2*t (i+1) ≤ t i + b i)
    (gu : ∀ i, g i ≤ 8*s i) (gl : ∀ i k, -2*s i ≤ g (i+k))
    (hg : ∀ i, f i ≤ 32*(g i - g (i+1)) + 4*(1/2)^i)
    (m n : ℕ) : mass f m n ≤ 1928 * envelope r b m := by sorry

theorem allocation (r : ℝ) (b f : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (hb : ∀ i, 0 ≤ b i) (hd : Antitone b) (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ m n, mass f m n ≤ envelope r b m) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ m n, mass a m n ≤ b m) ∧
      ∀ j, f j ≤ 16 * envelope r a j := by sorry

theorem reverseBudget (r : ℝ) (b a : ℕ → ℝ) (hr : 0 < r) (hr2 : 2*r^2 = 1)
    (ha : ∀ i, 0 ≤ a i) (ht : ∀ m n, mass a m n ≤ b m) (m n : ℕ) :
    mass (envelope r a) m n ≤ 4 * envelope r b m := by sorry

theorem slopeControl (I : Type) [Fintype I] (w z u : I → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, (u i)^2 ≤ 2*(z i)^2 + 2*y^2) :
    Real.exp (-(y^2)/2) * (∑ i, w i)^2 ≤
      (5 * (∑ i, w i) + 2 * residual w z) * influence w u := by sorry

end ForecastChallenge
