module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Direct traces and reciprocal interpolation

The interpolation bound uses reciprocal integers of a fixed parity.
The tail estimate assumes common leading coefficients of two normalized
averages. Their identification for random covers is a manuscript argument.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

def nodes (d : ℕ) : Finset ℕ := Icc 1 d

/-- Ideal denominators at the positive interpolation nodes. -/
def ideal (d i : ℕ) : ℝ := 32*(d:ℝ)^3/(i:ℝ)^2

/-- Integer samples of parity b with a decreasing additive correction. -/
def sample (d b i : ℕ) : ℕ := 2 * ⌈ideal d i / 2⌉₊ + 4*(d-i) + b

def weight (d : ℕ) (n : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ (nodes d).erase i, n i / |n i - n j|

def point (n : ℕ → ℝ) (i : ℕ) : ℂ := if i = 0 then 0 else (n i : ℂ)⁻¹

/-- Quantities needed to control the Lagrange basis near zero. -/
def Grid (d : ℕ) (n : ℕ → ℝ) : Prop :=
  (∀ i ∈ nodes d, 0 < n i) ∧ Set.InjOn n (nodes d : Set ℕ) ∧
  (∑ i ∈ nodes d, n i) ≤ 72*(d:ℝ)^3 ∧
  ∀ i ∈ nodes d, weight d n i ≤ 2

/-- Two normalized trace averages with common leading coefficients. -/
def Matched (n k : ℕ) (C : ℝ) (a b : ℝ) : Prop :=
  ∃ main : ℝ, |a - main| ≤ C * (k:ℝ)^6 / n^2 ∧ |b - main| ≤ C * (k:ℝ)^6 / n^2

end DirectTraces

open DirectTraces

namespace DirectTracesChallenge

theorem idealWeight (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i =
      2 * ∏ j ∈ nodes i, ((d:ℝ)-i+j) / (d+j:ℝ) := by sorry

theorem attenuation (d i : ℕ) (hi : i ∈ nodes d) :
    weight d (ideal d) i ≤ 2 * Real.exp (-((i:ℝ)^2)/(2*d)) := by sorry

theorem spacing (d b : ℕ) (hb : b ≤ 1) :
    (∀ i ∈ nodes d, 32*d ≤ sample d b i ∧ sample d b i % 2 = b ∧
      ideal d i ≤ sample d b i ∧ (sample d b i:ℝ) ≤ ideal d i + 8*d) ∧
    ∀ i ∈ nodes d, ∀ j ∈ nodes d, i < j →
      0 < ideal d i - ideal d j ∧
      ideal d i - ideal d j ≤ (sample d b i:ℝ) - sample d b j := by sorry

theorem rounded (d b i : ℕ) (hb : b ≤ 1) (hi : i ∈ nodes d) :
    weight d (fun j => (sample d b j:ℝ)) i ≤ 2 := by sorry

theorem total (d b : ℕ) (hb : b ≤ 1) :
    (∑ i ∈ nodes d, (sample d b i:ℝ)) ≤ 72*(d:ℝ)^3 := by sorry

theorem grid (d b : ℕ) (hb : b ≤ 1) :
    Grid d (fun i => (sample d b i:ℝ)) := by sorry

theorem basisBound (d : ℕ) (n : ℕ → ℝ) (z : ℂ) (hg : Grid d n)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) :
    (∑ i ∈ insert 0 (nodes d),
      ‖(Lagrange.basis (insert 0 (nodes d)) (point n) i).eval z‖) ≤ 3 * Real.exp 1 := by sorry

theorem cubic (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (hb : b ≤ 1) (hp : P.natDegree ≤ d) (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) : ‖P.eval z‖ ≤ 3 * Real.exp 1 * M := by sorry

theorem rational (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) (ht : ∑ j ∈ I, ‖a j * z‖ ≤ 1/2) :
    1/2 ≤ ‖∏ j ∈ I, (1 - a j * z)‖ ∧
    ‖P.eval z / ∏ j ∈ I, (1 - a j * z)‖ ≤ 6 * Real.exp 1 * M := by sorry

theorem series (d b : ℕ) (P : Polynomial ℂ) (M : ℝ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hd : 0 < d) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (ha : ∑ j ∈ I, ‖a j‖ ≤ 36*(d:ℝ)^3) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ 6 * Real.exp 1 * M * (72*(d:ℝ)^3)^j) ∧
      ∀ (r : ℕ) (z : ℂ), ‖z‖ * (72*(d:ℝ)^3) ≤ 1/2 →
      ‖P.eval z / (∏ j ∈ I, (1 - a j * z)) - ∑ j ∈ range r, c j * z^j‖ ≤
        12 * Real.exp 1 * M * (‖z‖ * (72*(d:ℝ)^3))^r := by sorry

theorem geometric (A M : ℝ) (r : ℕ) (f : ℕ → ℝ) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hf : ∀ j : ℕ, |f j| ≤ A * (M*2^j)^(3*r) * (1/2:ℝ)^(j*(3*r+1))) :
    Summable f ∧ |∑' j, f j| ≤ 2*A*M^(3*r) := by sorry

theorem cycle (v e f : ℕ) (hd : 2*v ≤ 2*e+f) (hs : e+f ≤ v) :
    e = v ∧ f = 0 := by sorry

theorem paired {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a b : ι → ℝ) (c d w : κ → ℝ) (M : ℝ)
    (hw : ∀ j ∈ J, |w j| ≤ M) :
    (∑ i ∈ I, ∑ j ∈ J, a i * b i * (c j * (d j * w j)))^2 ≤
      ((∑ i ∈ I, a i^2) * ∑ i ∈ I, b i^2) *
      ((∑ j ∈ J, c j^2) * (∑ j ∈ J, d j^2) * M^2) := by sorry

theorem detection {ι : Type} (I E : Finset ι) (p a b : ι → ℝ)
    (n k D : ℕ) (C : ℝ) (hn : 0 < n) (hd : 0 < D) (hs : E ⊆ I)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hpos : ∀ i ∈ I, a i ≤ b i)
    (he : ∀ i ∈ E, 1 ≤ (D:ℝ) * n * (b i - a i))
    (hm : Matched n k C (∑ i ∈ I, p i * a i) (∑ i ∈ I, p i * b i)) :
    ∑ i ∈ E, p i ≤ 2 * C * D * (k:ℝ)^6 / n := by sorry

theorem probability (C : ℝ) (p : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ p n)
    (hp : ∀ n : ℕ, 0 < n → p n ≤ C / n) :
    Tendsto p atTop (𝓝 0) := by sorry

end DirectTracesChallenge
