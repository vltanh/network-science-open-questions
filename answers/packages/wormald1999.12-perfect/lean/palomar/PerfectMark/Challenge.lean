module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PerfectMark

def profile (x : ℝ) :=
  1 + Real.exp (-x)^2 + 2*Real.exp (-x)*Real.cos x - 4*Real.exp (-x)

def flow (a s : ℝ) := a * Real.exp (-s)/(1-a+a*Real.exp (-s))

def mass (m : ℝ) (k : ℕ) := Real.exp (-m) * m^k / k.factorial

def shift (r : ℝ) (i : ℕ) :=
  -(r*(r+1)/2 + r*(r-1)/2 * (-1 : ℝ)^i)/r^i

end PerfectMark
-- END SHARED DEFINITIONS

open PerfectMark
open scoped Classical

namespace PerfectMarkChallenge

theorem repeated {I : Type} [Fintype I] (d z : I → ℝ) (b m : ℝ)
    (h : 0 < b) (hb : ∀ i, b ≤ d i) (hd : ∀ i, 0 ≤ d i)
    (hs : (∑ i, d i * (z i)^2) ≤ m) (j : I) :
    b * z j ^ 2 ≤ m ∧ (∑ i, d i * (z i)^4) ≤ m * m / b := by sorry

theorem duplicate {I J : Type} [Fintype I] [Fintype J]
    (f : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hu : ∑ j, y j = 1) (v : J → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    (∑ j, y j * v j * ∑ i, x i * f i j)^2 ≤
      ∑ i, ∑ k, x i * x k * |∑ j, y j * f i j * f k j| := by sorry

theorem projected {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (F : I → J → ℝ) (P : J → J → ℝ) (m : ℝ)
    (hv : ∀ j, 0 ≤ v j) (hp : ∀ j k, P j k ≤ m) :
    (∑ a, ∑ b, w a * w b * ∑ i, ∑ j, v i * v j * P i j *
      (F a i * F b i) * (F a j * F b j)) ≤
    m * ∑ i, ∑ j, v i * v j * (∑ a, w a * F a i * F a j)^2 := by sorry

theorem marked (x : ℝ) (hx : 0 ≤ x) :
    profile x ≤ 1 ∧ |profile x-1| ≤ 6*Real.exp (-x) := by sorry

theorem markedTilt {I : Type} [Fintype I] (t b : I → ℝ) (s : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ profile (Real.exp s*t i))
    (ht : ∀ i, 0 ≤ t i) :
    (∏ i, Real.exp ((Real.exp s-1)*t i)*b i) ≤
      Real.exp ((Real.exp s-1)*∑ i, t i) := by sorry

theorem collision {I : Type} [Fintype I] (A B : I → I)
    (ha : Function.Involutive A) (hb : Function.Involutive B) (x : I) :
    (univ.filter fun y => B (A x) = A y ∨ A (B x) = B y ∨
      A x = B y ∨ B x = A y).card ≤ 4 := by sorry

theorem transport (a s : ℝ) (ha : a ≤ 1) (hs : 0 ≤ s) :
    HasDerivAt (flow a) ((flow a s)^2 - flow a s) s ∧
    HasDerivAt (fun t => Real.log (1-a+a*Real.exp (-t))) (-flow a s) s := by sorry

theorem contraction {I : Type} [Fintype I]
    (A B : I → I → ℝ) (h e : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (he : 0 ≤ e) (hd : ∀ i j, |A i j - B i j| ≤ e)
    (ha : ∀ i, ∑ k, |A i k| ≤ 1/4) (hb : ∀ j, ∑ k, |B k j| ≤ 1/4)
    (i j : I) :
    |(1-h)*(A i j - B i j) + h * ∑ k, (A i k * A k j - B i k * B k j)| ≤
      (1-h/2)*e := by sorry

theorem likelihood {I : Type} [Fintype I] (p w f : I → ℝ) (z t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, |w i-z| ≤ t) :
    |(∑ i, p i * w i * f i) - z * (∑ i, p i * f i)| ≤
      t * ∑ i, p i * f i := by sorry

theorem weightedPoisson (m t : ℝ) :
    HasSum (fun k : ℕ => mass m k * t^k) (Real.exp (m*(t-1))) ∧
    HasSum (fun k : ℕ => mass m (k+1) * (k+1 : ℝ) * t^k) (m*Real.exp (m*(t-1))) := by sorry

theorem atom {I : Type} [Fintype I] (x y b : I → ℝ) (c : ℝ)
    (hb : ∀ i, |x i| ≤ b i) (hy : ∀ i, |y i| ≤ b i)
    (hc : ∀ i, |x i-y i| ≤ c) :
    |(∏ i, x i) - ∏ i, y i| ≤ ∑ i, c * ∏ j ∈ univ.erase i, b j := by sorry

theorem hazard (r : ℝ) :
    (r+1)*r * r/2 - (((r+1)*r)/2)^2 = -(r+1)*(r-1)*r^2/4 := by sorry

theorem secondMoment (r : ℝ) (hr : 1 < r) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) * (shift r (k+1))^2)
      (-r^2/2 * Real.log (1-1/r) - (r+1)*(r-1)*r^2/4 * Real.log (1-1/r^2)) := by sorry

end PerfectMarkChallenge
