module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Common stopping laws and path bounds

Finite occupation balances, Green rows, gradient currents, metric
Poincaré inequalities and directed path costs.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

variable {X I : Type} [Fintype X]

def Point (i z : X) : ℝ := if i = z then 1 else 0

def Prob (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Row multiplication by a transition matrix. -/
def advance (P : X → X → ℝ) (v : X → ℝ) (z : X) : ℝ := ∑ x, v x * P x z

/-- The common stationary row and the left inverse on centered rows. -/
structure Kernel (p : X → ℝ) (P Z : X → X → ℝ) : Prop where
  prob : Prob p
  pos : ∀ z, 0 < p z
  rows : ∀ x, Prob (P x)
  stat : ∀ z, advance P p z = p z
  inv : ∀ x z, Z x z - (∑ y, P x y * Z y z) = Point x z - p z

/-- Centered rows associated to a family of starting laws. -/
structure Starts (p : X → ℝ) (P : X → X → ℝ) (σ G : I → X → ℝ) : Prop where
  prob : ∀ i, Prob (σ i)
  center : ∀ i, ∑ z, G i z = 0
  solve : ∀ i z, G i z - advance P (G i) z = σ i z - p z

def Exit (P : X → X → ℝ) (σ μ v : X → ℝ) : Prop :=
  (∀ z, 0 ≤ v z) ∧ ∀ z, v z - advance P v z = σ z - μ z

def Feasible (P : X → X → ℝ) (σ : I → X → ℝ) (t : ℝ) : Prop :=
  ∃ μ, Prob μ ∧ ∀ i, ∃ v, Exit P (σ i) μ v ∧ ∑ z, v z ≤ t

def Envelope (G : I → X → ℝ) (w : X → ℝ) : Prop :=
  (∀ i z, 0 ≤ G i z + w z) ∧ ∀ z, ∃ i, G i z + w z = 0

def halfDist (Z : X → X → ℝ) (x y : X) : ℝ := (∑ i, |Z x i - Z y i|) / 2

/-- Positive current on a directed edge for a single source. -/
def current (Q Z : X → X → ℝ) (i x y : X) : ℝ :=
  Q x y * max (Z x i - Z y i) 0

structure Distance (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ i x y, d i y ≤ d i x + d x y

def mean (p : X → ℝ) (d : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x * p y * d x y

def second (p : X → ℝ) (d : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x * p y * d x y ^ 2

def energy (Q d : X → X → ℝ) : ℝ := ∑ x, ∑ y, Q x y * d x y ^ 2

def Poincare (p : X → ℝ) (Q : X → X → ℝ) (t : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, p x * f x ^ 2) - (∑ x, p x * f x) ^ 2 ≤
    t / 2 * energy Q (fun x y => f x - f y)

/-- Paired paths use an arc for at most one orientation of a pair. -/
def arcCost (p : X → ℝ) (d : X → X → ℝ) (uses : X → X → Prop) : ℝ :=
  ∑ x, ∑ y, if uses x y then p x * p y * d x y else 0

end StopRoutes

open StopRoutes

namespace StopRoutesChallenge

theorem commonLaw {X I : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (σ G : I → X → ℝ) (w : X → ℝ) (h : Kernel p P Z) (hg : Starts p P σ G)
    (hw : Envelope G w) : IsLeast {t | Feasible P σ t} (∑ z, w z) := by sorry

theorem pairLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (h : Kernel p P Z) (hg : Starts p P Point Z) (x y : X) :
    IsLeast {t | Feasible P (fun b : Bool => Point (if b then x else y)) t} (halfDist Z x y) := by sorry

theorem resetLaw {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (a : X → ℝ) (h : Kernel p P Z) (hg : Starts p P Point Z)
    (hr : ∀ i z, p i * Z i z = p z * Z z i)
    (ha : ∀ i z, 0 ≤ Z i z + a i * p z) (he : ∀ i, ∃ z, Z i z + a i * p z = 0) :
    (∀ i, IsLeast {t | ∃ v, Exit P (Point i) p v ∧ ∑ z, v z = t} (a i)) ∧
    IsLeast {t | Feasible P Point t} (∑ i, p i * a i) ∧
    ∀ x y, halfDist Z x y ≤ ∑ i, p i * a i := by sorry

theorem coupled {X : Type} [Fintype X] (Z C : X → X → ℝ) (x y : X)
    (hc : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, Z x i - Z y i = (∑ j, C i j) - ∑ j, C j i) :
    halfDist Z x y ≤ ∑ i, ∑ j, C i j := by sorry

theorem oscillation {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (f : X → ℝ) (x y : X) (t : ℝ) (hg : Starts p P Point Z)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hx : f x = 1) (hy : f y = 0)
    (ht : ∀ i, t * (f i - ∑ j, P i j * f j) = f i - ∑ j, p j * f j) :
    t ≤ halfDist Z x y := by sorry

theorem gradient {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (Q : X → X → ℝ) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) :
    (∀ i x y, 0 ≤ current Q Z i x y) ∧
    (∀ i x, (∑ y, (current Q Z i x y - current Q Z i y x)) = p x * (Point x i - p i)) ∧
    ∀ x y, (∑ i, current Q Z i x y) = Q x y * halfDist Z x y := by sorry

theorem firstMoment {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d) :
    mean p d ≤ ∑ x, ∑ y, Q x y * halfDist Z x y * d x y := by sorry

theorem tensor {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (t : ℝ) (hp : Prob p) (hq : ∀ x y, 0 ≤ Q x y) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d - (mean p d) ^ 2 ≤ t * energy Q d := by sorry

theorem transport {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ) (t : ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d ≤ (t + energy Q (halfDist Z)) * energy Q d := by sorry

theorem substitute {X : Type} [Fintype X] (Q Z a : X → X → ℝ)
    (hq : ∀ x y, 0 ≤ Q x y) (ha : ∀ x y, x ≠ y → halfDist Z x y ≤ a x y) :
    energy Q (halfDist Z) ≤ ∑ x, ∑ y, if x = y then 0 else Q x y * a x y ^ 2 := by sorry

theorem resistance {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (uses : X → X → Prop) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (hu : ∀ x y, uses x y → ¬uses y x)
    (hr : ∀ x y, Q x y * d x y ≤ 1) :
    arcCost p d uses ≤
      (∑ x, ∑ y, if x ≠ y ∧ 0 < Q x y then halfDist Z x y else 0) / 2 := by sorry

theorem lengthCost {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (uses : X → X → Prop) (a b : X) (l : X → X → ℝ) (n : ℝ)
    (hp : Prob p) (ha : 0 < Q a b)
    (hl : ∀ x y, uses x y → l x y ≤ n * (Q a b * d x y)) :
    arcCost p l uses / Q a b ≤ n * arcCost p d uses := by sorry

end StopRoutesChallenge
