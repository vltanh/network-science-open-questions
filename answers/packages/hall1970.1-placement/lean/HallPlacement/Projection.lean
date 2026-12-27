module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace HallPlacement
open Finset

variable {V : Type} [Fintype V]

abbrev Array2 (V : Type) := V → V → ℝ

def pair (P Q : Array2 V) : ℝ := ∑ a, ∑ b, P a b * Q a b

def relabel (Q : Array2 V) (π : Equiv.Perm V) : Array2 V :=
  fun a b => Q (π a) (π b)

def tr (P : Array2 V) : ℝ := ∑ a, P a a

/-- Symmetry and idempotence, written in terms of inner products of rows. -/
structure Projection (P : Array2 V) : Prop where
  symm : ∀ a b, P a b = P b a
  rows : ∀ a b, ∑ x, P a x * P b x = P a b

theorem permutes {P : Array2 V} (hp : Projection P) (π : Equiv.Perm V) :
    Projection (relabel P π) where
  symm a b := hp.symm (π a) (π b)
  rows a b := (Equiv.sum_comp π (fun x => P (π a) x * P (π b) x)).trans (hp.rows _ _)

theorem diagonal_sum (P : Array2 V) (π : Equiv.Perm V) :
    tr (relabel P π) = tr P := Equiv.sum_comp π (fun a => P a a)

theorem contraction {Q : Array2 V} (hq : Projection Q) (f : V → ℝ) :
    (∑ a, ∑ b, f a * (f b * Q a b)) ≤ ∑ x, f x * f x := by
  let g := fun x => ∑ a, f a * Q a x
  have h₁ : ∑ x, f x * g x = ∑ a, ∑ b, f a * (f b * Q a b) := by
    refine sum_congr rfl fun a _ => ?_
    simp only [g, mul_sum]
    exact sum_congr rfl fun b _ => by rw [hq.symm b a]
  have h₂ : ∑ x, g x * g x = ∑ a, ∑ b, f a * (f b * Q a b) := by
    simp only [g, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← hq.rows a b, mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h₃ : 0 ≤ ∑ x, (f x * f x - 2 * (f x * g x) + g x * g x) := by
    exact sum_nonneg fun x _ => by nlinarith [sq_nonneg (f x - g x)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, h₂] at h₃
  linarith

theorem pair_le_trace {P Q : Array2 V} (hp : Projection P) (hq : Projection Q) :
    pair P Q ≤ tr P := by
  calc
    _ = ∑ x, ∑ a, ∑ b, P x a * (P x b * Q a b) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← hp.rows a b, sum_mul]
      exact sum_congr rfl fun x _ => by rw [hp.symm x a, hp.symm x b]; ring
    _ ≤ ∑ x, ∑ a, P x a * P x a := sum_le_sum fun x _ => contraction hq (P x)
    _ = tr P := sum_congr rfl fun x _ => hp.rows x x

theorem overlap {P Q : Array2 V} (hp : Projection P) (hq : Projection Q)
    (π : Equiv.Perm V) : pair P (relabel Q π) ≤ min (tr P) (tr Q) := by
  refine le_min (pair_le_trace hp (permutes hq π)) ?_
  have h := pair_le_trace (permutes hq π) hp
  rw [diagonal_sum] at h
  simpa only [pair, mul_comm] using h

end HallPlacement
