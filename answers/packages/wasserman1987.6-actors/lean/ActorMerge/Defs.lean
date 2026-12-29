module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
namespace ActorMerge

variable {I X : Type}

def joint [Fintype I] (p : I → X → ℝ) (x : I → X) := ∏ i, p i (x i)

def flipSet (r : I → Equiv.Perm X) (b : I → Bool) (x : I → X) (i : I) :=
  if b i then r i (x i) else x i

def signMass [Fintype I] (u v : I → ℝ) (b : I → Bool) :=
  ∏ i, if b i then u i else v i

def heads [Fintype I] (b : I → Bool) :=
  (univ.filter fun i => b i = true).card

def weight [Fintype X] (p : X → ℝ) (E : Finset X) := ∑ x ∈ E, p x

def tail [Fintype X] (p : X → ℝ) (T : X → ℤ) (s : Finset X) (x : X) :=
  weight p (s.filter fun y => T x ≤ T y)

def cell [Fintype X] (g : X → I) (i : I) := univ.filter fun x => g x = i

def fail [Fintype X] (p : X → ℝ) (T : X → ℤ) (g : X → I) (q : ℝ) :=
  univ.filter fun x => tail p T (cell g (g x)) x < q * weight p (cell g (g x))

def profiles (s : Bool × Bool) (x y : ℝ) : ℝ :=
  (if s.1 then x else 0) + (if s.2 then y else 0)

def shared (s : Bool × Bool) (ai bi aj bj : ℝ) : ℝ :=
  profiles s ai bi + profiles s.swap aj bj

def Strip (z : I → ℝ) (t : I → ℝ) := ∀ i, t i < z i

end ActorMerge
-- END SHARED DEFINITIONS
