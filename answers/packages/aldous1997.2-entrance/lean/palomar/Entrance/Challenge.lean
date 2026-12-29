module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Entrance

def marked {V : Type} [Fintype V] (a : V → ℝ) (u : ℝ) :=
  univ.filter (fun i => a i ≤ u)

def work {V : Type} [Fintype V] (y a : V → ℝ) (u : ℝ) :=
  ∑ i ∈ marked a u, y i

def horizon {V : Type} [Fintype V] (y a : V → ℝ) (s q : ℝ) : ℕ → ℝ
  | 0 => s/q
  | n + 1 => (s + work y a (horizon y a s q n))/q

def drift {V : Type} [Fintype V] (y : V → ℝ) (q u : ℝ) :=
  (∑ i, y i * (1 - Real.exp (-(u*y i)))) - q*u

def size {V : Type} [Fintype V] (y : V → ℝ) :=
  ∑ i, y i * (min (y i) 1)^2

def squareSum (c : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (c i)^2

def late {Ω : Type} (B : Ω → ℝ → ℝ) (M T : Ω → ℝ) : Set Ω :=
  {ω | T ω ≤ 1/2 ∧ ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1/2), B ω u ≤ M ω - e}

end Entrance
-- END SHARED DEFINITIONS

open Entrance
open scoped Classical

namespace EntranceChallenge

theorem queueIdentity (I : Type) [Fintype I] (y a : I → ℝ) (s q : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : 0 ≤ s) (hq : 0 < q) :
    ∃ n ≤ Fintype.card I + 1,
      work y a (horizon y a s q n) - q * horizon y a s q n = -s ∧
      IsLeast {u : ℝ | 0 ≤ u ∧ work y a u - q * u ≤ -s} (horizon y a s q n) := by sorry

theorem curvature (I : Type) [Fintype I] (y : I → ℝ) (q : ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    size y ≤ 4 * (2 * drift y q 1 - drift y q 2) := by sorry

theorem driftTest (I : Type) [Fintype I] (y : I → ℝ) (q u e K : ℝ)
    (hy : ∀ i, 0 ≤ y i) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hu : 1/2 ≤ u) (hv : u ≤ 1)
    (hd : drift y q u ≤ e) (ht : -K-e ≤ drift y q 2) :
    |drift y q 1| + size y ≤ 5*K + 22*e := by sorry

theorem scaleBound (I : Type) [Fintype I] (y : I → ℝ) (q M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : size y ≤ M) :
    (∑ i, (y i)^3) ≤ (1+M)^2*M ∧
    0 ≤ (∑ i, (y i)^2) - q - drift y q 1 ∧
    (∑ i, (y i)^2) - q - drift y q 1 ≤ ∑ i, (y i)^3 := by sorry

theorem squareBudget (c : ℕ → ℝ) (τ t K : ℝ)
    (h : ∀ n (v : ℝ), 1 ≤ v →
      v * (squareSum c n - (τ-t)) ≤ K + ∑ i ∈ range n, c i) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ-t := by sorry

theorem identify (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (hC : C ≤ τ-t)
    (hb : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 →
      (τ-t-C)*u + (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : μ (late B M T) ≠ 0)
    (hi : MeasureTheory.Integrable M μ) (hj : MeasureTheory.Integrable N μ)
    (he : MeasureTheory.integral μ N = MeasureTheory.integral μ M) :
    τ = t ∧ ∀ i, c i = 0 := by sorry

theorem inputLimits (q s z m : ℕ → ℝ) (t : ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, 0 < s n)
    (hu : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto (fun n => (q n)^2 * s n - q n) Filter.atTop (nhds t))
    (hc : Filter.Tendsto (fun n => (q n)^3 * z n) Filter.atTop (nhds 1))
    (hm : Filter.Tendsto (fun n => q n * m n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => z n / (s n)^3) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => q n - 1 / s n) Filter.atTop (nhds t) ∧
    Filter.Tendsto (fun n => m n / s n) Filter.atTop (nhds 0) := by sorry

end EntranceChallenge
