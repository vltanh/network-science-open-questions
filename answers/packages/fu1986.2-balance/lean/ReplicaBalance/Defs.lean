module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ReplicaBalance

abbrev Spin (n : ℕ) := Fin n → Bool

/-- True records a negative spin. -/
def bit (b : Bool) : ℤ := if b then -1 else 1

def vec {k : ℕ} (s : Spin k) : Fin k → ℤ := fun a => bit (s a)

def flip {k : ℕ} (s : Spin k) : Spin k := fun a => !(s a)

def gauge {n : ℕ} (s t : Spin n) : Spin n := fun i => s i ^^ t i

def minus {n : ℕ} (s : Spin n) : Finset (Fin n) := univ.filter fun i => s i

def balanced {n : ℕ} (s : Spin n) : Prop := 2 * (minus s).card = n

def central (m : ℕ) : ℝ := m.centralBinom / (2 : ℝ)^(2*m)

/-- The product trace restricted to zero magnetization in each replica. -/
def restricted {k : ℕ} (n : ℕ) (w : Spin k → ℝ) : ℝ :=
  ∑ σ : Fin n → Spin k, if ∑ i, vec (σ i) = 0 then ∏ i, w (σ i) else 0

def full {k : ℕ} (n : ℕ) (w : Spin k → ℝ) : ℝ := (∑ s, w s)^n

def quadratic {k : ℕ} (Q : Fin k → Fin k → ℝ) (s : Spin k) : ℝ :=
  ∑ i, ∑ j, Q i j * (vec s i : ℝ) * (vec s j : ℝ)

def site {k : ℕ} (Q : Fin k → Fin k → ℝ) (s : Spin k) : ℝ :=
  Real.exp (quadratic Q s)

abbrev GroupRing (k : ℕ) := AddMonoidAlgebra ℝ (Fin k → ℤ)

def ct {k : ℕ} (x : GroupRing k) : ℝ := x.coeff 0

def symmetric {k : ℕ} (x : GroupRing k) : Prop := ∀ a, x.coeff (-a) = x.coeff a

def inventory {k : ℕ} (w : Spin k → ℝ) : GroupRing k :=
  ∑ s, AddMonoidAlgebra.single (vec s) (w s)

/-- Balanced outputs obtained by flipping spins of one sign only. -/
def targets {n : ℕ} (x : Spin n) : Finset (Spin n) :=
  univ.filter fun y => balanced y ∧ (minus x ⊆ minus y ∨ minus y ⊆ minus x)

def channel {n : ℕ} (x y : Spin n) : ℝ :=
  if y ∈ targets x then 1 / ((targets x).card : ℝ) else 0

def avg {n : ℕ} (f : Spin n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

/-- Average the energy over the relative spin changes in the balancing channel. -/
def smooth {n : ℕ} (H : Spin n → ℝ) (s : Spin n) : ℝ :=
  avg fun x => ∑ y, channel x y * H (gauge s (gauge x y))

def partition {n : ℕ} (H : Spin n → ℝ) : ℝ := ∑ s, Real.exp (H s)

def sectionSum {n : ℕ} (H : Spin n → ℝ) (θ : Spin n) : ℝ :=
  ∑ s, if balanced s then Real.exp (H (gauge θ s)) else 0

end ReplicaBalance
-- END SHARED DEFINITIONS
