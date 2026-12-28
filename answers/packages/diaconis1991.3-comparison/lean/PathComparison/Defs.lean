module

public import Mathlib.Basic.Real.Basic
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

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

/-- Directed incidences and underlying edges used by a demand. -/
def shared {P I F : Type} [Fintype P] (p : P → ℝ) (H : P → I → Prop)
    (path : P → Finset F) (i : I) (f : F) : ℝ :=
  ∑ q, if H q i ∧ f ∈ path q then p q else 0

def row {I F : Type} [Fintype F] (A : I → F → ℝ) (z : F → ℝ) (i : I) : ℝ :=
  ∑ f, A i f * z f

def scaled {I F : Type} (C : I → F → ℝ) (D : F → ℝ) (i : I) (f : F) : ℝ :=
  C i f / D f

def excess {I F : Type} [Fintype F] (A : I → F → ℝ) (i : I) : ℝ :=
  (∑ f, A i f) - 1

def slack {I F : Type} [Fintype F] (A : I → F → ℝ) (z : F → ℝ) (i : I) : ℝ :=
  ∑ f, A i f * (1 - z f)

def profile {F : Type} (z : F → ℝ) : Prop :=
  (∀ f, 0 < z f ∧ z f ≤ 1) ∧ ∃ f, z f = 1

def peak {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty v

def ratio {I F : Type} [Fintype F] [Fintype I] [Nonempty I]
    (A : I → F → ℝ) (z : F → ℝ) : ℝ :=
  peak (row A z)

/-- Concentrate the profile on a specified column. -/
def focus {F : Type} (f : F) (t : ℝ) (g : F) : ℝ :=
  if g = f then 1 else t

/-- Maximum in a column over directed rows. -/
def column {I F : Type} [Fintype I] [Nonempty I] (A : I → F → ℝ) (f : F) : ℝ :=
  peak (fun i => A i f)

end PathComparison
