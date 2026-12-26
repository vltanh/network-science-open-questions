module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open Finset

namespace PercolationEndpoint

/-- The integer line with one forward bond at each vertex. -/
abbrev LineWalk (x : ℤ) (n : ℕ) :=
  {f : Fin (n+1) → ℤ // f 0 = x ∧ Function.Injective f ∧
    ∀ i : Fin n, f i.succ = f i.castSucc + 1}

def WetLine (x : ℤ) (U : ℤ → Prop) : Set ℤ :=
  {y | ∃ n, ∃ f : LineWalk x n, f.val (Fin.last n) = y ∧
    ∀ i : Fin n, U (f.val i.castSucc)}

/-- An increasing transform of the probability of success. -/
noncomputable def phi (x : ℝ) : ℝ := x / (2-x)

def miss {I : Type*} (s : Finset I) (u : I → ℝ) : ℝ :=
  ∏ i ∈ s, (1-u i)

def budget (b p : ℝ) (k : ℕ) := b * (1 + (1-p)*k)

/-- First exits are indexed by I. An unused index may have weight zero.
Only finite partial sums are needed. -/
structure ExitBound {V I : Type*} (p b : ℝ) (h : V → ℝ)
    (w : V → I → ℝ) (dest : V → I → V) (u : V → ℕ → ℝ) : Prop where
  positive : 0 < b
  parameter : p ∈ Set.Ico (0 : ℝ) 1
  floor : ∀ x, b ≤ h x
  weight : ∀ x i, w x i ∈ Set.Icc (0 : ℝ) p
  mass : ∀ x (s : Finset I), ∑ i ∈ s, w x i * h (dest x i) ≤ h x
  prob : ∀ x k, u x k ∈ Set.Icc (0 : ℝ) 1
  union : ∀ x k (z : ℝ),
    (∀ s : Finset I, 1 - miss s (fun i ↦ w x i * u (dest x i) k) ≤ z) →
    u x (k+1) ≤ z

/-- Any nonempty collection of types that contains the origins of all its
positive-weight incoming exits contains every type. -/
def Communicates {C V I : Type*} (color : V → C)
    (w : V → I → ℝ) (dest : V → I → V) : Prop :=
  ∀ P : C → Prop, (∃ c, P c) →
    (∀ x i, 0 < w x i → P (color (dest x i)) → P (color x)) →
      ∀ c, P c

/-- A finite set of walk-count types supplies a bound uniform in the source. -/
def Majorizes {C V I : Type*} (color : V → C)
    (w : V → I → ℝ) (dest : V → I → V) (f : C → ℝ) : Prop :=
  ∀ x (s : Finset I), ∑ i ∈ s, w x i * f (color (dest x i)) ≤ f (color x)

/-- Mean of a function of n independent Bernoulli bits, with true of probability p. -/
noncomputable def coinMean (p : ℝ) : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f =>
    (1-p) * coinMean p n (fun ω ↦ f (Fin.cons false ω)) +
        p * coinMean p n (fun ω ↦ f (Fin.cons true ω))

/-- Finite cylinders approximate the union from below. The failure indicators are
decreasing and each individual success probability has the indicated upper bound. -/
def Cylinders {V I : Type*} (p : ℝ) (w : V → I → ℝ)
    (dest : V → I → V) (u : V → ℕ → ℝ) : Prop :=
  ∀ x k (z : ℝ), z < u x (k+1) →
    ∃ (n : ℕ) (s : Finset I) (F : I → (Fin n → Bool) → ℝ),
      (∀ i ∈ s, Antitone (F i) ∧ (∀ ω, 0 ≤ F i ω) ∧
        1 - w x i * u (dest x i) k ≤ coinMean p n (F i)) ∧
      z < 1 - coinMean p n (fun ω ↦ ∏ i ∈ s, F i ω)

/-- A bond label can occur in either direction. -/
def steps {V E : Type*} (arc : E → V → V → Prop) (U : E → Prop) (x y : V) :=
  ∃ e, U e ∧ arc e x y

def kept {E : Type*} (U H : E → Prop) (Z : E → Finset E) (eligible : E → Prop)
    (e : E) : Prop :=
  U e ∧ ¬(eligible e ∧ H e ∧ ∀ f ∈ Z e, U f ∧ ¬ H f)

end PercolationEndpoint
