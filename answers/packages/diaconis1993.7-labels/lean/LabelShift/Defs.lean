module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LabelShift

variable {V : Type}

/-- An exchange, indexed by an edge, with the number of occupied endpoints. -/
structure Moves (Ω E : Type) where
  go : E → Equiv.Perm Ω
  count : E → Ω → ℕ
  undo : ∀ e x, go e (go e x) = x
  stable : ∀ e x, count e (go e x) = count e x
  cap : ∀ e x, count e x ≤ 2
  idle : ∀ e x, count e x = 0 → go e x = x

variable {Ω E J I : Type}

def jump (τ : Equiv.Perm Ω) (f : Ω → ℝ) (x : Ω) := f x - f (τ x)

def cost [Fintype Ω] (τ : Equiv.Perm Ω) (f : Ω → ℝ) := (∑ x, jump τ f x ^ 2) / 2

def form [Fintype Ω] [Fintype E] (τ : E → Equiv.Perm Ω) (w : E → ℝ) (f : Ω → ℝ) :=
  ∑ e, w e * cost (τ e) f

def term [Fintype Ω] [Fintype E] (M : Moves Ω E) (w : E → ℝ)
    (s : ℕ → ℝ) (f : Ω → ℝ) :=
  ∑ e, w e * (∑ x, s (M.count e x) * (f x * jump (M.go e) f x))

def double (n : ℕ) : ℝ := if n = 2 then 1 else 0

/-- Contribution of the independent moves after extending by zero at collisions. -/
def tensor [Fintype Ω] [Fintype E] (M : Moves Ω E) (w : E → ℝ) (f : Ω → ℝ) :=
  ∑ e, w e * (∑ x, if M.count e x = 2 then 2 * f x ^ 2 else f x * jump (M.go e) f x)

def load [Fintype J] [Fintype I] (σ : J → I → E) (e : E) :=
  Fintype.card I * (∑ j, ∑ i, if σ j i = e then (1 : ℝ) else 0)

/-- A path comparison certificate with permuted starting configurations. -/
def Routes [Fintype I] (τ : E → Equiv.Perm Ω) (ρ : J → Equiv.Perm Ω)
    (σ : J → I → E) (π : J → I → Equiv.Perm Ω) : Prop :=
  ∀ (f : Ω → ℝ) j x, jump (ρ j) f x = ∑ i, jump (τ (σ j i)) f (π j i x)

/-- The tail below the second row may be padded by zero rows. -/
structure Diagram (I : Type) [Fintype I] (n j : ℕ) where
  width : ℕ
  second : ℕ
  rest : I → ℕ
  depth : I → ℕ
  ordered : second ≤ width
  bounded : ∀ i, rest i ≤ second
  deep : ∀ i, 2 ≤ depth i
  below : second + ∑ i, rest i = j
  size : width + j = n

def boxes (w y k : ℕ) := y * (w - y + 2 * k)

def twice [Fintype I] {n j : ℕ} (D : Diagram I n j) :=
  n*j + boxes D.width D.second 1 + ∑ i, boxes D.width (D.rest i) (D.depth i)

def price (n r : ℕ) := n - min r (n / 2) + 1

def scaled (S N : V → ℝ) (a : ℝ) (x : V) := a * N x + S x

/-- Zero-based spectral levels expressed by lower and upper subspaces. -/
structure Level [AddCommGroup V] [Module ℝ V] (Q N : V → ℝ) (i : ℕ) (v : ℝ) : Prop where
  low : ∃ U : Submodule ℝ V, i < Module.finrank ℝ U ∧ ∀ x ∈ U, Q x ≤ v * N x
  high : ∃ U : Submodule ℝ V, Module.finrank ℝ V ≤ i + Module.finrank ℝ U ∧
    ∀ x ∈ U, v * N x ≤ Q x

end LabelShift
-- END SHARED DEFINITIONS
