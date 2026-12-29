module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace EdgePoles

variable {L R I : Type}

def put (G : L → R → Prop) (f : L → R → ℂ) (x : L) (y : R) :=
  if G x y then f x y else 0

def first [Fintype R] (G : L → R → Prop) (f : L → R → ℂ) :=
  put G (fun x y => (∑ z, put G f x z) - f x y)

def second [Fintype L] (G : L → R → Prop) (f : L → R → ℂ) :=
  put G (fun x y => (∑ z, put G f z y) - f x y)

def witness (x y : Fin 3) : Prop := x ≠ 2 ∨ y ≠ 2

def sign (x : Fin 3) : ℂ := if x = 0 then 1 else if x = 1 then -1 else 0

def line (G : L → R → Prop) [Fintype L] [Fintype R]
    (f : L → R → ℂ) (a b : ℂ) : Prop :=
  f ≠ 0 ∧ first G f = a • f ∧ second G f = b • f

def factor (a b : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C (a*b) * Polynomial.X

def action [Fintype I] (w x : I → ℂ) (i : I) := (∑ j, w j * x j) - x i

def diag (a x : I → ℂ) (i : I) := a i * x i

def SimplePair [Fintype I] (w a : I → ℂ) : Prop :=
  ∀ U : Submodule ℂ (I → ℂ), (∀ x ∈ U, action w x ∈ U) →
    (∀ x ∈ U, diag a x ∈ U) → U = ⊥ ∨ U = ⊤

def sumRank [DecidableEq I] (w : I → ℂ) := Matrix.of (fun i j => w j - if i = j then 1 else 0)

def target [Fintype I] (s : I → ℂ) : Polynomial ℂ :=
  ∏ j, (Polynomial.X - Polynomial.C (s j))

def residue [Fintype I] [DecidableEq I] (a w : I → ℂ) (i : I) :=
  a i * w i * (∏ j ∈ univ.erase i, (a i - a j))

def poles (a : I → ℂ) : Option I → ℂ
  | none => -1
  | some i => a i

def weights [Fintype I] (a c : I → ℂ) (b : ℂ) : Option I → ℂ
  | none => b + 1 - ∑ i, c i / (a i + 1)
  | some i => c i / (a i + 1)

def lift [Fintype I] (G : L → R → Prop) (p : L → ℂ) (q : I → R → ℂ)
    (a : I → ℂ) (v : Option I → ℂ) :=
  put G fun x y => p x * v none + ∑ i, ((v (some i) - v none) / (a i + 1)) * q i y

/-- Vertex sum conditions for a pair of signed centers and groups of leaves. -/
structure Signals [Fintype I] [Fintype L] [Fintype R] (G : L → R → Prop)
    (p : L → ℂ) (q : I → R → ℂ) (a c : I → ℂ) (b : ℂ) : Prop where
  center : ∀ x, (∑ y, if G x y then p x else 0) = (b+1)*p x
  groups : ∀ x i, (∑ y, if G x y then q i y else 0) = c i * p x
  leaves : ∀ y i, (∑ x, if G x y then q i y else 0) = (a i + 1)*q i y
  inward : ∀ y, (∑ x, if G x y then p x else 0) = ∑ i, q i y
  root : ∃ x y, G x y ∧ p x = 1 ∧ ∀ i, q i y = 0
  branch : ∀ i, ∃ x y, G x y ∧ p x = 0 ∧ ∀ j, q j y = if j = i then 1 else 0

end EdgePoles
-- END SHARED DEFINITIONS

open EdgePoles
open scoped Classical

namespace EdgePolesChallenge

theorem negative :
    line witness (put witness (fun x _ => sign x)) 2 (-1) ∧
    line witness (put witness (fun _ y => sign y)) (-1) 2 ∧
    factor 2 (-1) = factor (-1) 2 ∧ (2 : ℂ) ≠ -1 := by sorry

theorem simple {I : Type} [Fintype I] (w a : I → ℂ)
    (hw : ∀ i, w i ≠ 0) (ha : Function.Injective a) : SimplePair w a := by sorry

theorem separate {I : Type} [Fintype I] (w w' : I → ℂ)
    (hw : (∑ i, w i) ≠ 0) (hne : (∑ i, w i) ≠ ∑ i, w' i) :
    ¬ ∃ e : (I → ℂ) ≃ₗ[ℂ] (I → ℂ), ∀ x, e (action w x) = action w' (e x) := by sorry

theorem atPole {I : Type} [Fintype I] [DecidableEq I] (w a : I → ℂ) (i : I) :
    (-(sumRank w * Matrix.diagonal a)).charpoly.eval (a i) = residue a w i := by sorry

theorem prescribe {I : Type} [Fintype I] [DecidableEq I] (w a s : I → ℂ)
    (ha : Function.Injective a) (hr : ∀ i, residue a w i = ∏ j, (a i - s j)) :
    (-(sumRank w * Matrix.diagonal a)).charpoly = target s := by sorry

theorem embedding {I L R : Type} [Fintype I] [Fintype L] [Fintype R]
    (G : L → R → Prop) (p : L → ℂ) (q : I → R → ℂ) (a c : I → ℂ) (b : ℂ)
    (ha : ∀ i, a i + 1 ≠ 0) (hs : Signals G p q a c b) :
    Function.Injective (lift G p q a) ∧ ∀ v,
      first G (lift G p q a v) = lift G p q a (action (weights a c b) v) ∧
      second G (lift G p q a v) = lift G p q a (diag (poles a) v) := by sorry

end EdgePolesChallenge
