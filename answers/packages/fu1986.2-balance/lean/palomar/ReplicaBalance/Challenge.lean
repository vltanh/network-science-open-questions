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

/-!
# Balance in the replica trace and the gauge average

Every even number of sites admits the sharp independent baseline
for a centrally symmetric column weight. An exact balancing channel
gives lower and upper bounds for the gauge average of the log partition
function, with scalar attenuation for every pair interaction.
-/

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

open ReplicaBalance
open scoped Classical

namespace ReplicaBalanceChallenge

theorem collision {k : ℕ} {x : GroupRing k} (hx : symmetric x) :
    0 ≤ ct (x^2) := by sorry

theorem comparison {m k : ℕ} {w u : GroupRing k} (hw : symmetric w) (hu : symmetric u)
    (h : ct (w * u^(2*m-1)) = ct (u^(2*m))) : ct (u^(2*m)) ≤ ct (w^(2*m)) := by sorry

theorem trace_ct {k : ℕ} (w : Spin k → ℝ) (n : ℕ) :
    restricted n w = ct (inventory w ^ n) := by sorry

theorem count_balanced (m : ℕ) :
    (univ.filter fun s : Spin (2*m) => balanced s).card = m.centralBinom := by sorry

theorem uniform (k m : ℕ) (a : ℝ) :
    restricted (2*m) (fun _ : Spin k => a) =
      central m ^ k * full (2*m) (fun _ : Spin k => a) := by sorry

theorem extremal {k : ℕ} (w : Spin k → ℝ) (hw : ∀ s, w (flip s) = w s) (m : ℕ) :
    central m ^ k * full (2*m) w ≤ restricted (2*m) w := by sorry

theorem replica {k : ℕ} (Q : Fin k → Fin k → ℝ) (m : ℕ) :
    0 ≤ Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ∧
    Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ≤
      k * Real.log (2*m+1 : ℝ) := by sorry

theorem transport (m : ℕ) :
    (∀ x y : Spin (2*m), 0 ≤ channel x y) ∧
    (∀ x : Spin (2*m), ∑ y, channel x y = 1) ∧
    (∀ y : Spin (2*m), central m * ∑ x, channel x y = if balanced y then 1 else 0) := by sorry

theorem contraction {m : ℕ} (hm : 0 < m) :
    ∃ ρ : ℝ, ∀ Q : Fin (2*m) → Fin (2*m) → ℝ, (∀ i, Q i i = 0) →
      ∀ s, smooth (quadratic Q) s = ρ * quadratic Q s := by sorry

theorem gauge_bound {m : ℕ} (H : Spin (2*m) → ℝ) :
    Real.log (central m * partition (smooth H)) ≤
      avg (fun θ => Real.log (sectionSum H θ)) ∧
    avg (fun θ => Real.log (sectionSum H θ)) ≤
      Real.log (central m * partition H) := by sorry

theorem pressure {m : ℕ} (hm : 0 < m) (Q : Fin (2*m) → Fin (2*m) → ℝ)
    (hq : ∀ i, Q i i = 0) {M : ℝ} (hp : 0 ≤ M) (hM : ∀ s, quadratic Q s ≤ M) :
    0 ≤ Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)) ∧
    (2*m : ℝ) * (Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)))^2 ≤ 4*M^2 := by sorry

end ReplicaBalanceChallenge
