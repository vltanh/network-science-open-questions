module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr

/-! Pair kernels, local moments and contact integrals. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory

noncomputable section

/-- A real observable with a measurable representative and a pointwise bound. -/
def BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop := Measurable f ∧ ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c

section Spokes

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- Each spoke receives the label of its leaf end, or a label outside D
for a vertex in the interior. -/
def hits (label : E → I) (D : Finset I) (T : Finset E) : ℤ :=
  if D ⊆ T.image label then (-1)^T.card else 0

def spokeSum (label : E → I) (D : Finset I) (S : Finset E) :=
  ∑ T ∈ S.powerset, hits label D T

/-- A selection reaches both roots and all required leaf ends.
A and B here are sets of available spokes. -/
def leafSum (label : E → I) (D : Finset I) (A B : Finset E) : ℤ :=
  ∑ T ∈ (A ∪ B).powerset, if T ⊆ A ∨ T ⊆ B then 0 else hits label D T

/-- In a block with at least two vertices the selections at the roots
must both be nonempty and together touch two distinct vertices. -/
def blockSum (A B : Finset E) : ℤ :=
  ∑ T ∈ A.powerset ×ˢ B.powerset,
    if T.1.Nonempty ∧ T.2.Nonempty ∧ 2 ≤ (T.1 ∪ T.2).card then
      (-1)^T.1.card * (-1)^T.2.card else 0

end Spokes

section Lens

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (W : α × α → ℝ)

/-- Mass of the lens in excluded-volume units. -/
def mass := μ.real Set.univ

/-- Neighbor volume within the lens. -/
def degree (x : α) := ∫ y, W (x,y) ∂μ

/-- Common neighbor volume of a marked pair. -/
def common (a : α × α) := ∫ z, W (a.1,z) * W (a.2,z) ∂μ

def pair := ∫ a, W a ∂μ.prod μ

def wedge := ∫ x, degree μ W x ^ 2 ∂μ

def triangle := ∫ a, W a * common μ W a ∂μ.prod μ

/-- Four cross bonds between two marked pairs. -/
def cross (a b : α × α) :=
  (W (a.1,b.1) * W (a.2,b.1)) * (W (a.1,b.2) * W (a.2,b.2))

def clique :=
  ∫ r : (α × α) × (α × α), W r.1 * W r.2 * cross W r.1 r.2
    ∂(μ.prod μ).prod (μ.prod μ)

end Lens

/-- Volume of two unit balls meeting at center distance one. -/
def p : ℝ := 5/16

/-- Threshold for the coupled cap estimate. -/
def τ : ℝ := 13/50

/-- Reciprocal marking weights on the unmarked pair, using the masses of
the two caps and the outside region. -/
def capWeight (a b o : ℝ) :=
  o^2 + o*(a+b) + (a^2+b^2)/3 + a*b/2

/-- Intersection and cap volumes on a marked pair, with the notation
(q,u,v,w) of the compensation lemma. -/
structure Caps (α : Type*) where
  q : α → ℝ
  u : α → ℝ
  v : α → ℝ
  w : α → ℝ

namespace Caps

variable {α : Type*} (f : Caps α)

def outside (x : α) := f.q x - f.u x - f.v x + f.w x

def weight (x : α) := capWeight (f.u x - f.w x) (f.v x - f.w x) (f.outside x)

/-- Averaging the two orderings avoids an extra reflection hypothesis. -/
def mean (x : α) := (f.u x + f.v x)/2

def gain (x : α) :=
  (f.u x * (f.q x - f.u x/2) + f.v x * (f.q x - f.v x/2))/2

end Caps

/-- Exterior field h, product of available volumes, close cross pairs, and
the difference h² minus the near-lens separated pairs and union close pairs. -/
structure Exterior (α : Type*) where
  h : α → ℝ
  available : α → ℝ
  c : α → ℝ
  gap : α → ℝ

/-- The clipped integral in the compensation lemma. -/
def clipped {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Exterior α) :=
  ∫ x, min (f.h x) τ * f.available x ∂μ

/-- Pair integral on opposite caps with one factor of the lens function. -/
def X₁ (y : ℝ) := y - 1957/53760

/-- Pair integral on opposite caps with two factors of the lens function. -/
def X₂ (y : ℝ) := y - 38513/1720320

/-- The articulated part of the fourth connected contact coefficient.
Arguments refer to the union except for the last, which is a difference. -/
def cutPart (P S Z dM : ℝ) :=
  -12*(P-2*(2789/71680)) + 4*(S-2*(10477/573440)) +
  24*(Z-2*(34439/860160)) - 12*dM

/-- The third connected contact coefficient from the path and triangle. -/
def third (A Y₁ H T : ℝ) :=
  3*(A-2*(2357/26880)) + 3*Y₁ - T - 6*(X₁ Y₁-H)

/-- Contact coefficients from partitions of the free vertices. -/
def contact₃ (Y k₃ : ℝ) := p^3 + 3*p*(1/8-Y) + k₃

def contact₄ (Y g₃ k₄ : ℝ) :=
  4*p*g₃ + 3*(1/8-Y)^2 - 6*p^2*(1/8-Y) - 3*p^4 + k₄

/-- A multi-affine polynomial on the unmarked edges. -/
def bondPoly {E : Type*} (S : Finset E) (c : Finset E → ℝ) (x : E → ℝ) :=
  ∑ T ∈ S.powerset, c T * ∏ e ∈ T, x e

/-- Coefficient at x^k of (1 - Σ_{i≥1} wᵢ xⁱ)^j, by multiplying one
copy at a time. -/
def powerCoeff (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | j+1, k => powerCoeff w j k -
      ∑ i ∈ Finset.range k, w (i+1) * powerCoeff w j (k-(i+1))

/-- Density normalization of the Lagrange diagonal. -/
def diagonal (w : ℕ → ℝ) (j : ℕ) := (-2:ℝ)^j / ((j:ℝ)+1) * powerCoeff w j j

/-- Renewal recurrence on the normalized Mayer coefficients with a
distinguished vertex. The index of a factor is its number of other vertices. -/
def Renewal (w u : ℕ → ℝ) : Prop :=
  u 0 = 1 ∧ ∀ n : ℕ, u (n+1) = ∑ i ∈ Finset.range (n+1), w (i+1) * u (n-i)

end

end VirialSigns
