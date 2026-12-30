module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutPrice

variable {E : Type}

def spend (c : E → ℕ) (A : Finset E) : ℕ := ∑ e ∈ A, c e

def cap (c : E → ℕ) (x : ℚ) (e : E) := min 1 (x * c e)

def score (c : E → ℕ) (R : ℕ) (x : ℚ) (C : Finset E) : ℚ :=
  (∑ e ∈ C, cap c x e) - x * R

def threshold (d : ℕ) : ℚ := 1 / (d : ℚ)

variable [DecidableEq E]

/-- L is the affordable prefix. The next cost d is attained in C minus L. -/
structure Split (c : E → ℕ) (R : ℕ) (C L : Finset E) (d : ℕ) : Prop where
  subset : L ⊆ C
  positive : 0 < d
  low : ∀ i ∈ L, c i ≤ d
  high : ∀ i ∈ C \ L, d ≤ c i
  nextCost : ∃ i ∈ C \ L, c i = d
  feasible : spend c L ≤ R
  full : R < spend c L + d

/-- Every affordable deletion from this cut leaves at least K items. -/
def Survives (c : E → ℕ) (R : ℕ) (C : Finset E) (K : ℕ) : Prop :=
  ∀ A ⊆ C, spend c A ≤ R → K ≤ (C \ A).card

/-- The clipped sum on each cut, before integer rounding. -/
def Certifies (c : E → ℕ) (R : ℕ) (D : Finset (Finset E)) (x b : ℚ) : Prop :=
  ∀ C ∈ D, b ≤ score c R x C

def price (K R u : ℕ) : ℚ := (K : ℚ) / ((K : ℚ) + R - u)

def guarantee (K R u : ℕ) : ℚ := price K R u * K

end CutPrice
-- END SHARED DEFINITIONS

open CutPrice
open scoped Classical

namespace CutPriceChallenge

theorem paths {P E : Type} [DecidableEq E] (p : Finset P) (arcs : P → Finset E)
    (c : P → ℕ) (r β γ : E → ℕ) (R a : ℕ) (x : ℚ) (hx : 0 ≤ x)
    (indep : (p : Set P).PairwiseDisjoint arcs)
    (cheap : ∀ i ∈ p, ∀ e ∈ arcs i, c i ≤ r e)
    (cross : ∀ i ∈ p, ∃ e ∈ arcs i, 1 ≤ a + β e + γ e)
    (budget : (∑ e ∈ p.biUnion arcs, r e * γ e) ≤ R) :
    let b := ⌈score c R x p⌉₊
    b ≤ b * a + ∑ e ∈ p.biUnion arcs, β e := by sorry

theorem uniform (k d R : ℕ) (hd : 0 < d) (a x : ℚ)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hv : a ≤ x * d) :
    k * a - x * R ≤ max 0 ((k : ℚ) - threshold d * R) := by sorry

theorem estimate {E : Type} [DecidableEq E] (c : E → ℕ) (R : ℕ)
    (x : ℚ) {A C : Finset E} (h : A ⊆ C) :
    score c R x C ≤ ((C \ A).card : ℚ) + x * ((spend c A : ℚ) - R) := by sorry

theorem affordable {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ} {C : Finset E}
    (low : spend c C ≤ R) (x : ℚ) (hx : 0 ≤ x) : ⌈score c R x C⌉₊ = 0 := by sorry

theorem optimum {E : Type} [DecidableEq E] {c : E → ℕ} {R d : ℕ} {C L : Finset E}
    (s : Split c R C L d) :
    (∀ x : ℚ, score c R x C ≤ score c R (threshold d) C) ∧
    ⌈score c R (threshold d) C⌉₊ = (C \ L).card ∧
    Survives c R C (C \ L).card := by sorry

theorem valid {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ}
    {D : Finset (Finset E)} {x b : ℚ} (hx : 0 ≤ x) (h : Certifies c R D x b)
    {C : Finset E} (hc : C ∈ D) : Survives c R C ⌈b⌉₊ := by sorry

theorem bound {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {C : Finset E} (pos : ∀ i ∈ C, 0 < c i)
    (surv : Survives c R C K) (size : K + u ≤ C.card)
    (x : ℚ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    min (x * K) ((K : ℚ) - x * ((R : ℚ) - u)) ≤ score c R x C := by sorry

theorem common {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    (pos : ∀ C ∈ D, ∀ i ∈ C, 0 < c i)
    (surv : ∀ C ∈ D, Survives c R C K) (size : ∀ C ∈ D, K + u ≤ C.card) :
    Certifies c R D (price K R u) (guarantee K R u) := by sorry

theorem sharp {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    {A B T : Finset E} (a : A ∈ D) (b : B ∈ D)
    (ca : spend c A = R + K) (tb : T ⊆ B) (ct : spend c T = u)
    (bt : (B \ T).card = K)
    {x z : ℚ} (h : Certifies c R D x z) :
    z ≤ guarantee K R u := by sorry

end CutPriceChallenge
