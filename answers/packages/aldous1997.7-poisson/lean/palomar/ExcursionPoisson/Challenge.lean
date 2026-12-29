module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcursionPoisson

def weight (r s : ℝ) := r^2*s/2 + r*s^2/2 + s^3/6

def rate (r s : ℝ) := r*s + s^2/2

def mass (x : ℕ → ℝ) (u : Finset ℕ) := ∑ i ∈ u, x i

def lift (h : Finset ℕ → ℝ) (s : Finset ℕ) := ∑ u ∈ s.powerset, h u

def dropAt (f : Finset ℕ → ℝ) (i : ℕ) (s : Finset ℕ) :=
  f s - f (s.erase i)

def linear (s : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ i ∈ s, x i * dropAt f i s

def quadratic (s : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, x i * x j * dropAt (dropAt f i) j s

def change (r a b y : ℝ) := y * (r*a + b/2 + 2*a^2/3) + y^2*a/2

def cost (r a b : ℝ) := r*a^2 + a*b + 2*a^3/3

end ExcursionPoisson
-- END SHARED DEFINITIONS

open ExcursionPoisson
open scoped Classical

namespace ExcursionPoissonChallenge

theorem deletion (r x y : ℝ) :
    weight r (x + y) = weight r x + weight (r+x) y := by sorry

theorem pair (r x y : ℝ) :
    Real.exp (-weight r (x+y)) =
      Real.exp (-weight r x) * Real.exp (-weight r y) *
        Real.exp (-(x*y*(r+(x+y)/2))) := by sorry

theorem derivative (r s : ℝ) :
    HasDerivAt (fun u => Real.exp (-weight u s))
      (-rate r s * Real.exp (-weight r s)) r := by sorry

theorem firstDrop (h : Finset ℕ → ℝ) (i : ℕ) :
    dropAt (lift h) i = lift (fun u => if i ∈ u then h u else 0) := by sorry

theorem linearLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    linear s x (lift h) = lift (fun u => mass x u * h u) s := by sorry

theorem quadraticLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    quadratic s x (lift h) = lift (fun u => (mass x u)^2 * h u) s := by sorry

theorem generator (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    lift (fun u => rate r (mass x u) * h u) s =
      r * linear s x (lift h) + quadratic s x (lift h) / 2 := by sorry

theorem bound (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hr : 0 ≤ r) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h₁ : ∀ i ∈ s, |dropAt f i s| ≤ 1)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s.erase i, |dropAt (dropAt f i) j s| ≤ 4/3) :
    |r * linear s x f + quadratic s x f / 2| ≤
      r * mass x s + (∑ i ∈ s, (x i)^2) / 2 +
      (2/3) * ∑ i ∈ s, ∑ j ∈ s.erase i, x i*x j := by sorry

theorem palmChange (r a b x : ℝ) :
    HasDerivAt (change r a b) ((r+x)*a + b/2 + 2*a^2/3) x := by sorry

theorem steinCost (s : Finset ℕ) (r a b : ℝ) (m x : ℕ → ℝ)
    (ha : ∑ i ∈ s, m i * x i = a)
    (hb : ∑ i ∈ s, m i * (x i)^2 = b) :
    (∑ i ∈ s, m i * change r a b (x i)) = cost r a b := by sorry

theorem signedSquare (s : Finset ℕ) (p z : ℕ → ℝ) (a k : ℝ)
    (hp : ∑ i ∈ s, p i = 1)
    (hm : ∑ i ∈ s, p i * z i = a)
    (hv : ∑ i ∈ s, p i * (z i-a)^2 = a) :
    (∑ i ∈ s, p i * ((z i+k-a)^2 - a)) = k^2 := by sorry

theorem clipping (s : Finset ℕ) (p q z : ℕ → ℝ) (c : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i) (hc : 0 ≤ c) :
    (∑ i ∈ s, q i * min c (z i)) - (∑ i ∈ s, p i * z i) ≤
      c * ∑ i ∈ s, |p i - q i| := by sorry

end ExcursionPoissonChallenge
