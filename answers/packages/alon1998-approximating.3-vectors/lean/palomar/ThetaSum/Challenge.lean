module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Filter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum

/-- An allocation at a common positive price per copy. -/
def Supports {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) (l : ℝ) : Prop :=
  0 < l ∧ ∀ (i : Fin n) (a : ℕ),
    p i * √(a : ℝ) - l * a ≤ p i * √(t i : ℝ) - l * t i

/-- Total projection of the copies onto the handle. -/
def value {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) : ℝ :=
  ∑ i, p i * √(t i : ℝ)

/-- A common upper bound for the excess over the continuous dual score. -/
def Fits (c e : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → e ≤ (c - j)^2 / (4 * (j : ℝ))

/-- Euclidean scalar product in real coordinates. -/
def pair {α : Type} [Fintype α] (u v : α → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Copies indexed by their parent and local index. -/
abbrev Copies {n : ℕ} (t : Fin n → ℕ) := Σ i, Fin (t i)

/-- Each copy has a shared direction and a centered private coordinate. -/
def lift {n : ℕ} {α : Type} (u : Fin n → α → ℝ) (t : Fin n → ℕ)
    (a : Copies t) : α ⊕ Copies t → ℝ :=
  Sum.elim (fun i => u a.1 i / √(t a.1 : ℝ))
    (fun b => (if a = b then 1 else 0) - (if a.1 = b.1 then 1 / (t a.1 : ℝ) else 0))

end ThetaSum

open ThetaSum
open scoped Classical

namespace ThetaSumChallenge

theorem greedy {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) :
    ∃ (t : Fin n → ℕ) (l : ℝ), ∑ i, t i = m ∧ Supports p t l := by sorry

theorem atPrice {n : ℕ} (p : Fin n → ℝ) (t s : Fin n → ℕ) (l : ℝ)
    (ht : Supports p t l) (hs : ∑ i, s i = ∑ i, t i) :
    value p s ≤ value p t := by sorry

theorem squareGrid (x : ℝ) (hx : 0 ≤ x) :
    ∃ j : ℕ, (x - √(j : ℝ))^2 ≤ 1 / 4 := by sorry

theorem allocation {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, ∑ i, t i = m ∧
      ((m : ℝ) - n / 4) * ∑ i, (p i)^2 ≤ (value p t)^2 := by sorry

theorem combine (x y e f : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : Fits x e) (hf : Fits y f) :
    Fits (x+y) (e+f-1/4) := by sorry

theorem envelope {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) (l : ℝ)
    (hn : 0 < n) (hp : ∀ i, 0 ≤ p i) (ht : Supports p t l) :
    ∃ c : ℝ, 0 ≤ c ∧ value p t = l * (((∑ i, t i : ℕ) : ℝ) + c) ∧
      Fits c ((∑ i, (p i / (2*l))^2) - c - ((n : ℝ) - 1) / 4) := by sorry

theorem gram {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ) (t : Fin n → ℕ)
    (hu : ∀ i, pair (u i) (u i) = 1) (a b : Copies t) :
    pair (lift u t a) (lift u t b) =
      if a.1 = b.1 then (if a = b then 1 else 0)
      else pair (u a.1) (u b.1) / (√(t a.1 : ℝ) * √(t b.1 : ℝ)) := by sorry

theorem transfer {n : ℕ} {α : Type} [Fintype α] (u : Fin n → α → ℝ)
    (h : α → ℝ) (m : ℕ) (hu : ∀ i, pair (u i) (u i) = 1) (hh : pair h h = 1)
    (hp : ∀ i, 0 ≤ pair (u i) h) (hp' : ∃ i, 0 < pair (u i) h)
    (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, Fintype.card (Copies t) = m ∧
      (∀ a, pair (lift u t a) (lift u t a) = 1) ∧
      (∀ a b, a ≠ b → (a.1 = b.1 ∨ pair (u a.1) (u b.1) = 0) →
        pair (lift u t a) (lift u t b) = 0) ∧
      ((m : ℝ) - n / 4) * ∑ i, (pair (u i) h)^2 ≤
        pair (∑ a, lift u t a) (∑ a, lift u t a) := by sorry

end ThetaSumChallenge
