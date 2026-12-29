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

open LabelShift
open scoped Classical

namespace LabelShiftChallenge

theorem split {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) :
    term M w (fun k => k) f = form M.go w f + term M w double f := by sorry

theorem collision {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) (hw : ∀ e, 0 ≤ w e) :
    form M.go w f ≤ tensor M w f := by sorry

theorem congestion {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (τ : E → Equiv.Perm Ω) (ρ : J → Equiv.Perm Ω) (σ : J → I → E)
    (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (C : ℝ) (f : Ω → ℝ)
    (hr : Routes τ ρ σ π) (hc : ∀ e, load σ e ≤ C * w e) :
    form ρ (fun _ => 1) f ≤ C * form τ w f := by sorry

theorem content {I : Type} [Fintype I] (n r j : ℕ) (D : Diagram I n j) (hj : j ≤ r) :
    2 * j * price n r ≤ twice D := by sorry

theorem universal {Ω E I : Type} [Fintype Ω] [Fintype E] [Fintype I]
    (M : Moves Ω E) (w : E → ℝ) (f : Ω → ℝ) (n r j : ℕ) (D : Diagram I n j)
    (Λ N : ℝ) (hw : ∀ e, 0 ≤ w e) (hj : j ≤ r) (hl : 0 ≤ Λ) (hn : 0 ≤ N)
    (ht : tensor M w f ≤ j * Λ * N) :
    price n r * form M.go w f ≤ Λ * (twice D / 2 : ℝ) * N := by sorry

theorem tight (n r p : ℕ) (hp : p = min r (n / 2)) :
    2 * p * price n r = n * p + boxes (n - p) p 1 := by sorry

theorem lower {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, a * K x ≤ H x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : i + j ≤ k) : b ≤ z := by sorry

theorem upper {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, H x ≤ a * K x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : k + Module.finrank ℝ V ≤ i + j + 1) : z ≤ b := by sorry

theorem homogeneous {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (K N : V → ℝ) (s d v : ℝ) (i : ℕ) (hd : 0 < d) (hi : Level K N i v) :
    Level (fun x => K x + s * N x) (fun x => d * N x) i ((v+s)/d) := by sorry

theorem obstruction {Ω E I J : Type} [Fintype Ω] [Fintype E] [Fintype I] [Fintype J]
    (σ : J → I → E) (π : J → I → Equiv.Perm Ω) (w : E → ℝ) (p C : ℝ)
    (f : Ω → ℝ) (g : E → Ω → ℝ) (a : J → I → Ω → ℝ) (t : J → Ω → ℝ)
    (ht : ∀ x, 4 * p * f x ^ 2 ≤ ∑ j, t j x ^ 2)
    (ha : ∀ j i x, a j i x ^ 2 ≤ 1)
    (hr : ∀ j x, t j x = ∑ i, a j i x * g (σ j i) (π j i x))
    (hc : ∀ e, load σ e ≤ C * w e) :
    4 * p * (∑ x, f x ^ 2) ≤ C * (∑ e, w e * ∑ x, g e x ^ 2) := by sorry

end LabelShiftChallenge
