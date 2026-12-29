module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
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
namespace MarkedLaw

def F (t s : ℝ) := ((s-t)^3+t^3)/6

def logWeight (t l s w : ℝ) := -t*l + w - F t s

def ratio (r : ℝ) := (6*r+1)*(6*r+5)/(24*(r+1))

def index (r : ℝ) := 3*r + 1/2

def coefficient : ℕ → ℝ
  | 0 => 1
  | n+1 => ratio n * coefficient n

def flux (R : ℕ) (A : ℝ → ℝ) :=
  3*(R:ℝ) * coefficient R * A (index R + 1)

def target (m : ℕ) :=
  Real.sqrt (2/3) * (5/18)^m / (Nat.factorial (2*m) : ℝ)

end MarkedLaw
-- END SHARED DEFINITIONS

open MarkedLaw
open scoped Classical

namespace MarkedLawChallenge

theorem shift (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by sorry

theorem insertion (t l s w u x a : ℝ) :
    Real.exp (logWeight t l (s+x) (w + (l-u)*x + a)) =
      Real.exp (a - u*x - F t x) * Real.exp (logWeight (t-x) l s w) := by sorry

theorem many (t l s w : ℝ) (n : ℕ) (u x a : ℕ → ℝ) :
    Real.exp (logWeight t l (s + ∑ i ∈ range n, x i)
      (w + ∑ i ∈ range n, ((l-u i)*x i + a i))) =
    Real.exp (-F t (∑ i ∈ range n, x i)) *
      (∏ i ∈ range n, Real.exp (a i - u i*x i)) *
      Real.exp (logWeight (t - ∑ i ∈ range n, x i) l s w) := by sorry

theorem cancel (a : ℝ) (k : ℕ) :
    Real.exp a * (Real.exp (-a) * a^k / (k.factorial : ℝ)) = a^k / (k.factorial : ℝ) := by sorry

theorem riccati (z v w : ℝ) :
    (-1+z/2+3*z^2*v)^2 - 1 - z*(-1+z/2+3*z^2*v) +
      3*z^2*(1/2+6*z*v+3*z^2*(w-v^2)) =
    z^2 * (5/4 + (18*z-6)*v + 9*z^2*w) := by sorry

theorem step (n : ℕ) :
    6*((n:ℝ)+1) * coefficient (n+1) =
      (9*(n:ℝ)*((n:ℝ)+1)+5/4) * coefficient n := by sorry

theorem damping (t b s : ℝ) (hb : 0 ≤ b) (ht : t ≤ b) (hs : 0 ≤ s) :
    s^3/8 - 32*b^3/3 ≤ F t s := by sorry

theorem kernel (r : ℝ) (hr : 0 < r) :
    ratio r * ratio (r+1) * (r/2) /
      ((3*r/2)*(3*r/2+1)*(3*r/2+2)) ≤ 1/3 := by sorry

theorem contraction (f : ℝ → ℝ) (b M q : ℝ) (hq : q < 1)
    (hb : ∀ t ≤ b, |f t| ≤ M)
    (hs : ∀ c : ℝ, (∀ t ≤ b, |f t| ≤ c) → ∀ t ≤ b, |f t| ≤ q*c) :
    ∀ t ≤ b, f t = 0 := by sorry

theorem contour (t y : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) :
    (A (y-2) - t^2 * A y)/2 =
    (y-1/2)*A (y+1) - y*(y+2)/2 * A (y+4) := by sorry

theorem balance (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (r : ℕ) :
    coefficient r * ((A (index r-2) - t^2*A (index r))/2) =
      flux r A - flux (r+1) A := by sorry

theorem telescope (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (n : ℕ) :
    (∑ r ∈ range n, coefficient r * ((A (index r-2) - t^2*A (index r))/2)) =
      -flux n A := by sorry

theorem half (m : ℕ) :
    (m.factorial : ℝ) * (∏ i ∈ range m, ((i:ℝ)+1/2)) =
      ((2*m).factorial : ℝ)/4^m := by sorry

theorem bicyclic (m : ℕ) :
    Real.sqrt (2/3) * ((5:ℝ)/24)^m /
      (3^m * ((m.factorial : ℝ) * ∏ i ∈ range m, ((i:ℝ)+1/2))) =
      target m := by sorry

end MarkedLawChallenge
