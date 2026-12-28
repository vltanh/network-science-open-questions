module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-!
# Strict order of top-line probabilities

The formal results include a quantitative order theorem for
normalized rows under explicit transform, loss and limit hypotheses.
The manuscript supplies the multigraph interpretation, coefficient
certificates and the application to the kernel recurrence.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TopOrder

/-- A fractional expression for the last-step loss. -/
def loss (a b c u t : ℝ) : ℝ := (2+5*u)*t / (a+(b+c*u)*t)

/-- Numerators of the unrestricted coefficients into column i. -/
def middle (k i : ℝ) : ℝ := 2*((i-1)*(k+2*i+1)+i*(k+2*i-1))

def far (k i : ℝ) : ℝ := (k+2*i-3)*(k+2*i+1)

/-- Ratio immediately before the last column. -/
def near (k : ℝ) : ℝ := 3*k*(k-1)/(2*(3*k-1))

/-- Oriented determinant at columns i and j. -/
def gap (h e : ℕ → ℝ) (i j : ℕ) : ℝ := h i*e j-e i*h j

/-- Positive column indices through twice the excess. -/
def row (r : ℕ) := Icc 1 (2*r)

/-- A finite weighted row transform. -/
def act (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (i : ℕ) :=
  ∑ v ∈ s, a i v*h v

/-- Nonnegative minors in the indicated source and target sets. -/
def minors (s t : Finset ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i < j → ∀ v ∈ s, ∀ w ∈ s, v < w → 0 ≤ gap (a i) (a j) v w

/-- Ordered ratios in one row, in cross-multiplied form. -/
def ordered (s : Finset ℕ) (h e : ℕ → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → 0 ≤ gap h e i j

end TopOrder
-- END SHARED DEFINITIONS

open TopOrder
open scoped Classical

namespace TopOrderChallenge

theorem halfStep (l x y z a b c d f g : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hp : l*y ≤ x^2) (hq : x*z ≤ y^2) (hr : 0 < c^2-a*f)
    (hs : (2*c*d-a*g-b*f)^2 < 4*(c^2-a*f)*(d^2-b*g)) :
    (a*x+b*l)*(f*z+g*y) < (c*y+d*x)^2 := by sorry

theorem coefficientRatio (l u p q b : ℝ) (hl : 0 < l) (hu : 1 ≤ u) (hq : 0 < q)
    (he : p/q = l/u + 3*(1-b/q)) (hb : l*b ≤ 4*(u-1)*(q-b)) :
    l/u + 3*l/(l+4*(u-1)) ≤ p/q := by sorry

theorem lossMono (a b c u v t s : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ v) (ht : 0 < t) (hs : t ≤ s)
    (hd : 2*c*t ≤ 5*(a+b*t)) :
    loss a b c u t ≤ loss a b c v s := by sorry

theorem compareLoss (a b c d f g x y u t s : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 < f) (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : u ≤ t) (ht : 0 < t) (hs : t ≤ s)
    (hp : 2*c*t ≤ 5*(a+b*t)) (hq : 2*g*t ≤ 5*(d+f*t))
    (hr : (2+5*x*t)*(d+(f+g*(y*t))*t) < (2+5*y*t)*(a+(b+c*(x*t))*t)) :
    loss a b c (x*u) t < loss d f g (y*t) s := by sorry

theorem lastLoss (k : ℝ) (hk : 2 ≤ k) :
    (2+5*near k) / (middle k (k+1)+far k (k+1)*near k) < 5 / far k (k+2) := by sorry

theorem crossing (k i : ℝ) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    4*i^2*(far k (i+1)-5) < (middle k i-2)*(middle k (i+1)-2) := by sorry

theorem expandGap (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (h e : ℕ → ℝ) (i j : ℕ) :
    gap (act s a h) (act s a e) i j = ∑ v ∈ s, ∑ w ∈ s,
      if v < w then gap (a i) (a j) v w * gap h e v w else 0 := by sorry

theorem gain (x y u v p q : ℝ) (hx : 0 < x) (hu : 0 < u) (hp : u ≤ p)
    (he : 0 ≤ x*v-u*y) (hf : 0 < u*q-p*v) :
    x*v-u*y < x*q-p*y := by sorry

theorem propagate (s t : Finset ℕ) (a : ℕ → ℕ → ℝ) (h e p : ℕ → ℝ)
    (ho : ordered s h e) (hm : minors s t a)
    (hd : ∀ i ∈ s, a i i = 1) (hz : ∀ i ∈ s, ∀ j ∈ s, i < j → a i j = 0)
    (hh : ∀ i ∈ t, 0 < act s a h i)
    (he : ∀ i ∈ t, 0 < act s a e i ∧ act s a e i ≤ p i)
    (hf : ∀ i ∈ t, ∀ j ∈ t, i < j → 0 < gap (act s a e) p i j)
    (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t) (hij : i < j) :
    0 < gap (act s a h) p i j ∧
    (i ∈ s → j ∈ s → gap h e i j < gap (act s a h) p i j) := by sorry

theorem strictLimit (h e : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (ho : ordered (row 1) (h 1) (e 1))
    (hm : ∀ r, 1 ≤ r → minors (row r) (row (r+1)) (a r))
    (hd : ∀ r, 1 ≤ r → ∀ i ∈ row r, a r i i = 1)
    (hz : ∀ r, 1 ≤ r → ∀ i ∈ row r, ∀ j ∈ row r, i < j → a r i j = 0)
    (hr : ∀ r, 1 ≤ r → h (r+1) = act (row r) (a r) (h r))
    (hh : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1), 0 < h (r+1) i)
    (he : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1),
      0 < act (row r) (a r) (e r) i ∧ act (row r) (a r) (e r) i ≤ e (r+1) i)
    (hf : ∀ r, 1 ≤ r → ∀ i ∈ row (r+1), ∀ j ∈ row (r+1), i < j →
      0 < gap (act (row r) (a r) (e r)) (e (r+1)) i j)
    (hp : ∀ i, 1 ≤ i → Tendsto (fun r => h r i) atTop (𝓝 (p i)))
    (hq : ∀ i, 1 ≤ i → Tendsto (fun r => e r i) atTop (𝓝 1))
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    p j < p i ∧ ∀ r, 2 ≤ r → j ≤ 2*r →
      0 < gap (h r) (e r) i j ∧ gap (h r) (e r) i j < p i-p j := by sorry

theorem enclosure (h e : ℕ → ℝ) (p : ℝ) (r : ℕ)
    (hd : ∀ m, r ≤ m → h m ≤ h (m+1) ∧ h (m+1)-h m ≤ e (m+1)-e m)
    (hh : Tendsto h atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 1)) :
    h r ≤ p ∧ p ≤ h r+(1-e r) := by sorry

end TopOrderChallenge
