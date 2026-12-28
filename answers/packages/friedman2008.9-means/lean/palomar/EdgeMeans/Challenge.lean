module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Means at the spectral edge of regular graphs

Finite trace and averaging estimates control counts and changes of
measure. A truncation bound and a limit criterion apply to means.
Spectral, probabilistic and special function inputs are in the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeMeans

variable {V : Type} [Fintype V]

/-- Trace power for a family of squared and scaled eigenvalues. -/
def moment (x : V → ℝ) (k : ℕ) := ∑ i, x i ^ k

/-- Number of entries reaching a threshold. -/
def above (x : V → ℝ) (a : ℝ) := ∑ i, if a ≤ x i then (1 : ℝ) else 0

/-- Shift a sequence of raw moments by subtracting a constant from the variable. -/
def centered (s : ℕ → ℝ) (b : ℝ) (k : ℕ) :=
  ∑ i ∈ range (k+1), s i * (-b)^(k-i) * (k.choose i : ℝ)

/-- Expectation in a finite measure. -/
def avg (p x : V → ℝ) := ∑ i, p i * x i

/-- Clip both tails at the same magnitude. -/
def clip (r x : ℝ) := max (-r) (min x r)

/-- Classical membership test for the exceptional outcomes. -/
def exceptional (p : V → ℝ) (G : Set V) := ∑ i, if i ∈ G then 0 else p i

/-- Restrict a function to the controlled outcomes, assigning zero elsewhere. -/
def kept (G : Set V) (x : V → ℝ) (i : V) := if i ∈ G then x i else 0

end EdgeMeans

open EdgeMeans

namespace EdgeMeansChallenge

theorem ratios (s c : ℕ → ℝ) (K : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ u)
    (hs : ∀ i, s (i+2) = s (i+1) + c i * s i) (j : ℕ) (hj : j ≤ K) :
    1 ≤ s j ∧ s j ≤ (1+u)^j := by sorry

theorem counts {V : Type} [Fintype V] (x : V → ℝ) (a : ℝ) (j k l : ℕ)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hj : j ≤ k) (hk : k ≤ l) :
    a^k * above x a ≤ moment x k ∧
    moment x k ≤ a^(k-j) * moment x j + above x a + moment x l := by sorry

theorem independent {V : Type} [Fintype V] (p y : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hy : avg p y = 0)
    (k : ℕ) (hk : Even k) (x : ℝ) :
    x^k ≤ avg p (fun i => (x + y i)^k) := by sorry

theorem signs (A B x y : ℝ)
    (ha : 0 < A) (ha' : A ≤ 36/100)
    (hb : 25/100 ≤ B) (hb' : B ≤ 26/100)
    (hx : x ≤ A^3/(2*B^2))
    (hy : 1 - Real.sqrt ((A+B)^2/2 + B^2 + A*B/3) ≤ y) :
    x < 38/100 ∧ 45/100 < y ∧ x-y < 0 := by sorry

theorem power (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) (j : ℕ) :
    |x^(j+1)-y^(j+1)| ≤ ((j:ℝ)+1)*M^j*|x-y| := by sorry

theorem translate (s t : ℕ → ℝ) (b e : ℝ) (k : ℕ)
    (h : ∀ i ≤ k, |s i - t i| ≤ e) :
    |centered s b k - centered t b k| ≤ e*(1+|b|)^k := by sorry

theorem surgery {V W : Type} [Fintype V] [Fintype W]
    (w : V → W → ℝ) (x : V → ℝ) (y : W → ℝ) (a b : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (ha : ∀ i, a ≤ ∑ j, w i j) (hb : ∀ j, ∑ i, w i j ≤ b)
    (hc : ∀ i j, 0 < w i j → x i ≤ y j) :
    a * (∑ i, x i) ≤ b * (∑ j, y j) := by sorry

theorem likelihood {V : Type} [Fintype V] (p L x : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (avg p (fun i => L i * x i))^2 ≤
      avg p (fun i => L i ^ 2) * avg p (fun i => x i ^ 2) := by sorry

theorem truncation {V : Type} [Fintype V] (p x : V → ℝ) (G : Set V)
    (r M : ℝ) (hp : ∀ i, 0 ≤ p i) (hr : 0 < r)
    (hx : ∀ i, i ∉ G → |x i| ≤ M) :
    |avg p x - avg p (fun i => clip r (x i))| ≤
      avg p (kept G (fun i => x i ^ 2)) / r + M * exceptional p G := by sorry

theorem convergence (m e : ℕ → ℝ) (z : ℝ → ℕ → ℝ) (a : ℝ → ℝ) (C b : ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hz : ∀ r > 0, Filter.Tendsto (z r) Filter.atTop (nhds (a r)))
    (ha : Filter.Tendsto a Filter.atTop (nhds b))
    (hm : ∀ r > 0, ∀ n, |m n - z r n| ≤ C/r + e n) :
    Filter.Tendsto m Filter.atTop (nhds b) := by sorry

end EdgeMeansChallenge
