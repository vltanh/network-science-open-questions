module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Cooling

variable {V : Type}

abbrev Kernel (V : Type) := V → V → ℝ

def mass (β H : ℝ) (h : V → ℝ) (x : V) := Real.exp (β*(H-h x))

def accept (β : ℝ) (h : V → ℝ) (x y : V) := Real.exp (-β * max 0 (h y - h x))

def bit (A : V → Prop) (x : V) : ℝ := if A x then 1 else 0

def band (U T : V → Prop) (x : V) := U x ∧ ¬T x

def restrict (A : V → Prop) (p : Kernel V) : Kernel V :=
  fun x y => if A x ∧ A y then p x y else 0

/-- The original transition, an unnormalized reversible weight for the killed
kernel, a lower bound on expansion and an upper bound on leakage. -/
structure Step (V : Type) where
  p : Kernel V
  w : V → ℝ
  phi : ℝ
  error : ℝ

variable [Fintype V]

def mean (w f : V → ℝ) := ∑ x, w x * f x

def sq (w f : V → ℝ) := mean w (fun x => (f x)^2)

def act (K : Kernel V) (f : V → ℝ) (x : V) := ∑ y, K x y * f y

def flux (w : V → ℝ) (K : Kernel V) (F : V → V → ℝ) :=
  ∑ x, ∑ y, w x * K x y * F x y

def stay (w : V → ℝ) (K : Kernel V) (f : V → ℝ) :=
  flux w K (fun x y => min (f x) (f y))

def form (w : V → ℝ) (K : Kernel V) (f g : V → ℝ) :=
  flux w K (fun x y => f x * g y)

def rate (a : ℝ) := 1 - a^2 / 2

structure Expands (w : V → ℝ) (K : Kernel V) (a : ℝ) : Prop where
  wt : ∀ x, 0 ≤ w x
  pos : ∀ x y, 0 ≤ K x y
  rows : ∀ x, (∑ y, K x y) ≤ 1
  balance : ∀ x y, w x * K x y = w y * K y x
  lo : 0 ≤ a
  hi : a ≤ 1
  cut : ∀ A : V → Prop, stay w K (bit A) ≤ (1-a) * mean w (bit A)

/-- Backward probabilities of staying in A for every transition. -/
def alive (A : V → Prop) : List (Step V) → V → ℝ
  | [] => fun _ => 1
  | s :: ss => act (restrict A s.p) (alive A ss)

def gain : List (Step V) → ℝ
  | [] => 1
  | s :: ss => (rate s.phi)^2 * gain ss

def escape (A : V → Prop) : List (Step V) → ℝ
  | [] => 0
  | s :: ss => mean s.w (fun x => 1 - ∑ y, restrict A s.p x y) + escape A ss

/-- The successive reversible weights cannot decrease. -/
inductive Growing (A : V → Prop) : (V → ℝ) → List (Step V) → (V → ℝ) → Prop
  | last {w z} (le : ∀ x, w x ≤ z x) : Growing A w [] z
  | more {w s ss z} (le : ∀ x, w x ≤ s.w x)
      (bound : Expands s.w (restrict A s.p) s.phi)
      (rest : Growing A s.w ss z) : Growing A w (s :: ss) z

/-- Backward evaluation of a terminal payoff under the original transitions. -/
def run : List (Step V) → (V → ℝ) → V → ℝ
  | [], f => f
  | s :: ss, f => act s.p (run ss f)

def leaks : List (Step V) → ℝ
  | [] => 0
  | s :: ss => s.error + leaks ss

structure Control (U T : V → Prop) (s : Step V) : Prop where
  pos : ∀ x y, 0 ≤ s.p x y
  rows : ∀ x, ∑ y, s.p x y = 1
  forward : ∀ x, band U T x → act s.p (fun y => 1 - bit U y) x ≤ s.error
  retain : ∀ x, T x → act s.p (fun y => 1 - bit T y) x ≤ s.error
  nonneg : 0 ≤ s.error

structure Phase (U T : V → Prop) (ss : List (Step V)) (w z : V → ℝ) (r : ℝ) : Prop where
  nested : ∀ x, T x → U x
  control : ∀ s ∈ ss, Control U T s
  path : Growing (band U T) w ss z
  pos : ∀ x, 0 ≤ w x
  scale : ∀ x, band U T x → 0 < w x ∧ gain ss * (∑ y, z y) ≤ w x * r^2
  radius : 0 ≤ r

inductive Schedule : (V → Prop) → (V → Prop) → List (Step V) → ℝ → Prop
  | done (U) : Schedule U U [] 0
  | add {U T G ss rest w z r b} (one : Phase U T ss w z r)
      (tail : Schedule T G rest b) : Schedule U G (ss ++ rest) (r + leaks ss + b)

end Cooling
-- END SHARED DEFINITIONS
