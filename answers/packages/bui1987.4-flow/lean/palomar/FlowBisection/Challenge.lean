module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FlowBisection

def BallCut {V : Type} (D : V → V → ℕ) (r : ℕ) :=
  ∃ u v : V, u ≠ v ∧ ∃ C : Set V,
    (∀ z, D u z ≤ r → z ∈ C) ∧ (∀ z, D v z ≤ r → z ∉ C)

def Necessary {V : Type} (D : V → V → ℕ) (d b r : ℕ) :=
  BallCut D r ∧ ∃ a F : ℕ,
    (r ≤ 1 → a ≤ d+1) ∧ F ≤ (d+1)*d*a ∧ (d+1)*b ≤ F

def Geodesic {V : Type} (D : V → V → ℕ) :=
  ∀ u v : V, ∀ i : ℕ, i ≤ D u v → ∃ z, D u z = i ∧ i + D v z = D u v

def loss (n d b x t : ℝ) := (d+1)*(n*t-b*x)

end FlowBisection
-- END SHARED DEFINITIONS

open FlowBisection
open scoped Classical

namespace FlowBisectionChallenge

theorem noRadius {V : Type} (D : V → V → ℕ) (d b : ℕ)
    (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (hw : d*(d+1) < b) (r : ℕ) : ¬ Necessary D d b r := by sorry

theorem powerFamily {V : Type} (D : V → V → ℕ) (m : ℕ)
    (hm : 2 ≤ m) (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (r : ℕ) : ¬ Necessary D (m^4) (m^9) r := by sorry

theorem histories (C : ℕ → ℕ) (A B : ℕ) (hB : 0 < B)
    (h : 2*B ≤ A) (k : ℕ)
    (hs : ∀ i, i < k → A*C i ≤ B*C (i+1)) : 2^k * C 0 ≤ C k := by sorry

theorem projection (good bad tied : ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hp : 0 ≤ good+bad) (ht : 0 ≤ tied) (hb : tied ≤ bad)
    (hs : bad ≤ ε*(good+bad)) : tied ≤ ε*(good+tied) := by sorry

theorem smallBoundary (d l h t e : ℝ) (hd : 20 ≤ d)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hs : 0 < l+h)
    (he : 2*e ≤ d*l/20+2*l) (ht : t ≤ d*l/3+(d-1)*h/2) :
    (d+1)*t < d*(d*(l+h)-t-2*e) := by sorry

theorem improving (s : Finset ℕ) (a t u : ℕ → ℝ) (d : ℝ)
    (hd : 20 ≤ d) (hne : s.Nonempty)
    (ha : ∑ i ∈ s, a i ≤ (s.card : ℝ)*d/20)
    (ht : ∀ i ∈ s, t i ≤ d/3) (hu : ∀ i ∈ s, u i ≤ 1) :
    ∃ i ∈ s, a i + t i + u i < d/2 := by sorry

theorem certificate (n d b x t c : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hx : 0 < x) (hb : 256*(d+1)*b < n*d)
    (hgap : d*x ≤ 256*c) (hflow : loss n d b x t ≤ n*d*c) :
    t < c := by sorry

theorem exchange (cut b t u c e : ℝ)
    (hc : t < c) (he : u < e) (hcut : b+c+e ≤ cut+t+u) : b < cut := by sorry

end FlowBisectionChallenge
