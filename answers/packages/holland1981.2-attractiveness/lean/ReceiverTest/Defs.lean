module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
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
namespace ReceiverTest

def totalSq {V : Type} [Fintype V] (x : V → ℝ) := ∑ i, (x i)^2

def energy {V : Type} [Fintype V] (a b : V → ℝ) :=
  ∑ i, ∑ j, (a i + b j)^2

def loss (p q r s a b c : ℝ) :=
  p*c^2 + q*(a+c)^2 + r*(b+c)^2 + s*(1-a-b-c)^2

def D (d y : ℝ) := 2*(y*Real.log (y/d)-y+d)

def rem (d z : ℝ) := D d (d+z) - z^2/d

def spread {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :=
  (∑ j, D d (d+z j)) - D (Fintype.card V*d) (Fintype.card V*d+∑ j, z j)

def mass {V : Type} [Fintype V] (p X : V → ℝ) (t : ℝ) :=
  ∑ i, if X i ≤ t then p i else 0

def crossing (t : ℝ) :=
  if t < 1 then 1/t - 1/(-Real.log (1-t)) else 1/t

def available {V : Type} (u r : V → ℝ) : Prop :=
  ∀ i, 0 ≤ r i ∧ (0 < u i → 0 < r i)

def objective {V : Type} [Fintype V] (u v r t : V → ℝ) : ℝ :=
  (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) - (∑ i, r i) * (∑ j, t j)

def prob (d : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-d) * d^k / (Nat.factorial k : ℝ)

def phi (d : ℝ) := ∑' k : ℕ, prob d k * D d k

def off {V : Type} [Fintype V] (f : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

def dyadGap {V : Type} [Fintype V] (w : V → V → ℝ) (a : ℝ) :=
  (∑ i, ∑ j, w i j) -
    off (fun i j => Real.log (1 + w i j + w j i + a * w i j * w j i)) / 2

def cdfError (F G : ℝ → ℝ) (ε : ℝ) : Prop := ∀ x, |F x - G x| ≤ ε

def diagonalCost {V : Type} [Fintype V] (t s : V → ℝ) :=
  ∑ i, t i * s i / (1 - t i - s i)

def redistribute {V : Type} [Fintype V] (t s : V → ℝ) (i j : V) :=
  (1 + s i / (1-t i-s i) + t j / (1-t j-s j)) / (1 + diagonalCost t s)

def transport {V : Type} [Fintype V] (N : ℝ) (t s : V → ℝ) (i j : V) :=
  if i = j then 0 else N * t i * s j * redistribute t s i j

def likelihood {V : Type} [Fintype V] (u v : V → ℝ) (M : ℝ) (r t : V → ℝ) (a : ℝ) :=
  (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) + M * Real.log a -
  off (fun i j => Real.log (1 + r i*t j + r j*t i + a*(r i*t j)*(r j*t i))) / 2

def penalty (z w h k b : ℝ) :=
  let u := z*h
  let v := w*k
  z*(h-1)^2 + w*(k-1)^2 + b*u*v * (1 + Real.log b) + (u+v)^2/2 + (u+v)^3

end ReceiverTest
-- END SHARED DEFINITIONS
