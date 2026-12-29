module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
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
namespace ExcursionMax

def F (t x : ℝ) := ((x - t)^3 + t^3) / 6

def C (t : ℝ) := 800 * max t 0 ^ 3 / 3

def alt (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1 : ℝ)^j * n.choose j

def moment (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑' n : ℕ, p n * n.choose j

def cdfSum (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1 : ℝ)^j * moment p j

end ExcursionMax
-- END SHARED DEFINITIONS

open ExcursionMax
open scoped Classical

namespace ExcursionMaxChallenge

theorem split (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by sorry

theorem monotonicity (t a b : ℝ) (hab : a ≤ b) : F t a ≤ F t b := by sorry

theorem tilt (z m : ℝ) : z * m ≤ 3 * z ^ 2 / 20 + 5 * m ^ 2 / 3 := by sorry

theorem drift (t s : ℝ) (hs : 0 ≤ s) : 19 * s^3 / 120 - C t ≤ F t s := by sorry

theorem envelope (t : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, 0 ≤ x i)
    (hy : ∀ i < n, y i ≤ 3 * (x i)^3 / 20) :
    Real.exp (-F t (∑ i ∈ range n, x i)) * (∏ i ∈ range n, Real.exp (y i)) ≤
      Real.exp (C t) * (∏ i ∈ range n, Real.exp (-(x i)^3 / 120)) := by sorry

theorem alternating (n k : ℕ) :
    alt (n+1) k = (-1 : ℝ)^k * n.choose k := by sorry

theorem truncation (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ)) (k : ℕ) :
    |cdfSum p k - p 0| ≤ moment p (k+1) := by sorry

theorem inversion (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ))
    (D B : ℝ) (hb : ∀ j, moment p j ≤ D * (B^j / (j.factorial : ℝ))) :
    HasSum (fun j => (-1 : ℝ)^j * moment p j) (p 0) := by sorry

theorem cutoff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b^(k+1) - a^(k+1) ≤ (↑k+1) * (b-a) * b^k := by sorry

theorem cells (t : ℝ) (a x b : ℕ → ℝ) (k : ℕ)
    (ha : ∀ i < k, a i ≤ x i) (hb : ∀ i < k, x i ≤ b i) :
    Real.exp (-F t (∑ i ∈ range k, b i)) ≤ Real.exp (-F t (∑ i ∈ range k, x i)) ∧
    Real.exp (-F t (∑ i ∈ range k, x i)) ≤ Real.exp (-F t (∑ i ∈ range k, a i)) := by sorry

end ExcursionMaxChallenge
