module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Joint laws of excess and deficiency

The analytic statements include Gaussian integration under an envelope
and total variation transfer on moving finite spaces. The parameters of
the precision matrix use the mean degree and its subcritical conjugate.
-/

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DenseMoments

def trees (c q : ℝ) := (q/c) * (1-q/2)

def missing (c q : ℝ) := q/c * (1+(c-q)+(c-q)^2/2)

def vertices (c q : ℝ) := 1 - missing c q

def edges (c q : ℝ) := (1-q)*(c-q)^2/(2*c)

def degreeVar (c q : ℝ) :=
  (c-q)^2*(1-q/c) + 2*edges c q - 4*(edges c q)^2/vertices c q

def sizeVar (c q : ℝ) :=
  trees c q * q / (2*(1-q)*(1-q/2)^2) + vertices c q * q / (1-q)^3 +
  edges c q * q*(1+q)/(1-q)^4

def slope (q : ℝ) := 1/(1-q/2) + q/(1-q)^2

def rate (c q : ℝ) := 2*edges c q / vertices c q - 2

/-- Entries of the symmetric precision matrix in tree and vertex coordinates. -/
def entryA (u b A B s : ℝ) := 1/u - 1/b + 4/A + s^2/B

def entryB (b A B s t d : ℝ) := -1/b - 2*d/A + s*t/B

def entryC (v b A B t d : ℝ) := 1/v - 1/b + d^2/A + t^2/B

def det (u v b A B s t d : ℝ) :=
  entryA u b A B s * entryC v b A B t d - (entryB b A B s t d)^2

/-- The residual slope and mean identities use the same tilt in both coefficients. -/
def precisionDet (c q : ℝ) :=
  det (trees c q) (vertices c q) (edges c q) (degreeVar c q) (sizeVar c q)
    (slope q) (1/(1-q)^2) (rate c q)

def phase (b t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * x) * Complex.exp (-(b:ℂ) * x^2)

end DenseMoments
-- END SHARED DEFINITIONS

open DenseMoments
open scoped Classical

namespace DenseMomentsChallenge

theorem centers (c q : ℝ) (hc : c ≠ 0) :
    edges c q = c/2 - 1 + trees c q + vertices c q ∧
    c/2 - 1 + trees c q = ((c-1)^2 - (1-q)^2)/(2*c) ∧
    2*(c/2 - 1 + trees c q) - vertices c q =
      (3*(c-1)^2-3*(1-q)^2-(1-q)*(c-q)^2)/(2*c) := by sorry

theorem pendant (d h : ℕ) (hh : h ≤ d) (z : ℝ) :
    ∑ k ∈ range (h+1), (h.choose k : ℝ) * (1-z)^k * z^(d-k) = z^(d-h) := by sorry

theorem deficit (c n d s : ℝ) (hc : 1 ≤ c) (hn : 0 < n)
    (hs : 0 ≤ s) (hd : s ≤ d) (hu : 2*d ≤ n) :
    -(2*c*d^2/n) ≤ (c*n-2*s)*Real.log (1-d/n) + c*d ∧
    (c*n-2*s)*Real.log (1-d/n) + c*d ≤ 2*d^2/n := by sorry

theorem tailStep (u v : ℝ) :
    u * Real.exp (1-u+v) ≤ Real.exp v := by sorry

theorem summation (p q : ℕ → ℝ) (C r : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ r) (hu : r < 1)
    (hp : Summable p) (hq : Summable q) (he : ∀ i, |p i - q i| ≤ C*r^i) :
    |(∑' i, p i) - ∑' i, q i| ≤ C/(1-r) := by sorry

theorem scaling (m n i j e : ℕ) (h : n + e = m + i + j)
    (c : ℝ) (hc : c * n = 2*(m:ℝ)) :
    (2:ℝ)^m * c^i * c^j * (n:ℝ)^e * (m:ℝ)^m * (n:ℝ)^n =
      (n:ℝ)^(2*m) * (n:ℝ)^i * (n:ℝ)^j * c^e * c^n := by sorry

theorem balance (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    2*edges c q = (c-q)*(1-q/c-(c-q)*q/c) ∧
    trees c q / (1-q/2) + vertices c q / (1-q) + edges c q * q/(1-q)^2 = 1 := by sorry

theorem fourier (F : ℕ → ℝ → ℂ) (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hu : ∀ n x, ‖F n x‖ ≤ Real.exp (-a*x^2))
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (phase b t x))) :
    Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (((Real.pi:ℂ)/b)^(1/2:ℂ) * Complex.exp (-(t:ℂ)^2/(4*b)))) := by sorry

theorem reduction (u v b A B s t d G h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : b ≠ 0) (ha : A ≠ 0) (hz : B ≠ 0)
    (hd : d = 2*b/v-2) (hg : G = A-4*b+4*b^2/v) (hh : h = b-u-v) :
    b*u*v*A*B * det u v b A B s t d =
      G*(h*(B+u*s^2+v*t^2)+(u*s+v*t)^2) - 4*b^2*h*t^2 := by sorry

theorem slopes (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0) :
    trees c q * slope q + vertices c q * (1/(1-q)^2) =
      1 - (c/2-1)*q/(1-q)^2 ∧
    sizeVar c q + trees c q * slope q ^ 2 + vertices c q * (1/(1-q)^2)^2 =
      (1-q^2/c)/(1-q)^2 + 2*q/(1-q)^2 - (c/2-1)*(q/(1-q)^2)^2 := by sorry

theorem determinant (c q : ℝ) (hc : c ≠ 0) (hx : 1-q ≠ 0) (hy : 1-q/2 ≠ 0)
    (hu : trees c q ≠ 0) (hv : vertices c q ≠ 0) (hb : edges c q ≠ 0)
    (ha : degreeVar c q ≠ 0) (hz : sizeVar c q ≠ 0) :
    precisionDet c q =
      c/((1-q)*trees c q*vertices c q*degreeVar c q*sizeVar c q) := by sorry

theorem positive (u v b A B s t d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < A) (hz : 0 < B) (he : 0 < det u v b A B s t d)
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < entryA u b A B s * x^2 + 2*entryB b A B s t d*x*y + entryC v b A B t d*y^2 := by sorry

theorem localMass {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e f : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i = 1) (hv : ∑ i, q i = 1)
    (he : 0 ≤ e) (hs : ∀ i ∈ s, (1-e)*q i ≤ p i)
    (hf : 1-f ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i-q i| ≤ 2*(e+f) := by sorry

theorem totalVariation {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n, (1-e)*q n i ≤ p n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by sorry

theorem productLaw {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p q a b c : ∀ n, I n → ℝ) (s : ℕ → ∀ n, Finset (I n))
    (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ n i, 0 ≤ q n i)
    (hu : ∀ n, ∑ i, p n i = 1) (hv : ∀ n, ∑ i, q n i = 1)
    (hl : ∀ k, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ i ∈ s k n,
      q n i * a n i * b n i * c n i ≤ p n i ∧
      1-e ≤ a n i ∧ 1-e ≤ b n i ∧ 1-e ≤ c n i)
    (ht : ∀ e : ℝ, 0 < e → ∃ k, ∀ᶠ n in atTop, 1-e ≤ ∑ i ∈ s k n, q n i) :
    Tendsto (fun n => ∑ i, |p n i - q n i|) atTop (𝓝 0) := by sorry

end DenseMomentsChallenge
