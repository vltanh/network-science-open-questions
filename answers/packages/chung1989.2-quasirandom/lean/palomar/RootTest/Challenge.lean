module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RootTest

variable {V : Type}

def transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) : List (H →ₗ[ℝ] H) → H →ₗ[ℝ] H
  | [] => T
  | D :: Ds => T.comp (D.comp (transfer T Ds))

def SymmetricMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) := ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)

def PositiveMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →ₗ[ℝ] H) := ∀ x, x ≠ 0 → 0 < inner ℝ x (D x)

def act [Fintype V] (P : V → V → ℝ) (x : V → ℝ) (i : V) := ∑ j, P i j * x j

def equalScores [Fintype V] (P : V → V → ℝ) (x y : V → ℝ) (r s : ℕ) :=
  ∀ i, x i ^ r * act P x i ^ s = y i ^ r * act P y i ^ s

def evenReach (P : V → V → ℝ) :=
  ∀ i j, Relation.ReflTransGen (fun a b => ∃ c, 0 < P a c ∧ 0 < P b c) i j

def same (a r s : ℕ) (x : ℝ) :=
  (1+x^a)^r * (1-x^(a+1))^s

def opposite (a r s : ℕ) (x : ℝ) :=
  (1-x^a)^r * (1+x^(a+1))^s

def isolation (e : ℕ) (A : ℝ) :=
  (((1/2 : ℝ)^(e-2))^2 / ((e : ℝ)^6 * A))^4

end RootTest
-- END SHARED DEFINITIONS

open RootTest
open scoped Classical

namespace RootTestChallenge

theorem gluing (I J : Type) [Fintype I] [Fintype J] (w : I → J → ℝ) (q : ℝ) :
    (∑ i, ((∑ j, w i j) - q)^2) =
    (∑ i, ∑ j, ∑ k, w i j * w i k) - 2*q*(∑ i, ∑ j, w i j) + Fintype.card I * q^2 := by sorry

theorem transferZero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (Ds : List (H →ₗ[ℝ] H)) (hT : SymmetricMap T)
    (hD : ∀ D ∈ Ds, PositiveMap D) (x : H) :
    transfer T Ds x = 0 ↔ T x = 0 := by sorry

theorem monotoneScores (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (he : x^r*u^s = y^r*v^s) :
    (x-y)*(u-v) ≤ 0 ∧ ((x-y)*(u-v) = 0 → x=y) ∧
      (s ≤ r → (x*u-y*v)*(Real.log x - Real.log y) ≤ 0) := by sorry

theorem positiveRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : 0 ≤ ∑ i, (x i - y i) * (act P x i - act P y i)) : x = y := by sorry

theorem scalingRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : s ≤ r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : ∀ i j, 0 ≤ P i j) (hsym : ∀ i j, P i j = P j i) (hc : evenReach P) :
    x = y := by sorry

theorem cancellation (a r s : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (hs : 2*r ≤ s) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 3/5 ∧ same a r s x = opposite a r s x := by sorry

theorem normalize (a r s e : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (he : 2*r ≤ e)
    (x C : ℝ) (hx : 0 < x) (hu : x ≤ 3/5) (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ b*(1+x) ≤ 1 ∧ b^e*C*opposite a r s x = (1/2 : ℝ)^e := by sorry

theorem gap (e : ℕ) (he : 2 ≤ e) (A q δ v : ℝ) (hA : 0 < A)
    (hd : δ^2 ≤ A*q) (hv : 0 < v)
    (hb : (1/2 : ℝ)^(e-2)*v ≤ (e : ℝ)^3*δ*v) :
    isolation e A ≤ q^4 := by sorry

theorem sampleObstruction (I : Type) [Fintype I] (w Q M : I → ℝ)
    (k K η : ℝ) (hk : 1 ≤ k) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hq : η - 6/k^2 ≤ ∑ i, w i * Q i) (hm : ∑ i, w i * M i ≤ K/k^2) :
    ∃ i, η ≤ Q i - k*M i + (K+6)/k := by sorry

end RootTestChallenge
