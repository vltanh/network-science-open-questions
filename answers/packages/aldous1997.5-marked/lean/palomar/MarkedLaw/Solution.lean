module

public import MarkedLaw.Profiles

public section
open Finset
open MarkedLaw
open scoped Classical

namespace MarkedLawChallenge

theorem shift (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by
  exact MarkedLaw.shift t x y

theorem insertion (t l s w u x a : ℝ) :
    Real.exp (logWeight t l (s+x) (w + (l-u)*x + a)) =
      Real.exp (a - u*x - F t x) * Real.exp (logWeight (t-x) l s w) := by
  exact MarkedLaw.insertion t l s w u x a

theorem many (t l s w : ℝ) (n : ℕ) (u x a : ℕ → ℝ) :
    Real.exp (logWeight t l (s + ∑ i ∈ range n, x i)
      (w + ∑ i ∈ range n, ((l-u i)*x i + a i))) =
    Real.exp (-F t (∑ i ∈ range n, x i)) *
      (∏ i ∈ range n, Real.exp (a i - u i*x i)) *
      Real.exp (logWeight (t - ∑ i ∈ range n, x i) l s w) := by
  exact MarkedLaw.many t l s w n u x a

theorem cancel (a : ℝ) (k : ℕ) :
    Real.exp a * (Real.exp (-a) * a^k / (k.factorial : ℝ)) = a^k / (k.factorial : ℝ) := by
  exact MarkedLaw.cancel a k

theorem riccati (z v w : ℝ) :
    (-1+z/2+3*z^2*v)^2 - 1 - z*(-1+z/2+3*z^2*v) +
      3*z^2*(1/2+6*z*v+3*z^2*(w-v^2)) =
    z^2 * (5/4 + (18*z-6)*v + 9*z^2*w) := by
  exact MarkedLaw.riccati z v w

theorem step (n : ℕ) :
    6*((n:ℝ)+1) * coefficient (n+1) =
      (9*(n:ℝ)*((n:ℝ)+1)+5/4) * coefficient n := by
  exact MarkedLaw.step n

theorem damping (t b s : ℝ) (hb : 0 ≤ b) (ht : t ≤ b) (hs : 0 ≤ s) :
    s^3/8 - 32*b^3/3 ≤ F t s := by
  exact MarkedLaw.damping t b s hb ht hs

theorem kernel (r : ℝ) (hr : 0 < r) :
    ratio r * ratio (r+1) * (r/2) /
      ((3*r/2)*(3*r/2+1)*(3*r/2+2)) ≤ 1/3 := by
  exact MarkedLaw.kernel r hr

theorem contraction (f : ℝ → ℝ) (b M q : ℝ) (hq : q < 1)
    (hb : ∀ t ≤ b, |f t| ≤ M)
    (hs : ∀ c : ℝ, (∀ t ≤ b, |f t| ≤ c) → ∀ t ≤ b, |f t| ≤ q*c) :
    ∀ t ≤ b, f t = 0 := by
  exact MarkedLaw.contraction f b M q hq hb hs

theorem contour (t y : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) :
    (A (y-2) - t^2 * A y)/2 =
    (y-1/2)*A (y+1) - y*(y+2)/2 * A (y+4) := by
  exact MarkedLaw.contour t y A ha

theorem balance (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (r : ℕ) :
    coefficient r * ((A (index r-2) - t^2*A (index r))/2) =
      flux r A - flux (r+1) A := by
  exact MarkedLaw.balance t A ha r

theorem telescope (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (n : ℕ) :
    (∑ r ∈ range n, coefficient r * ((A (index r-2) - t^2*A (index r))/2)) =
      -flux n A := by
  exact MarkedLaw.telescope t A ha n

theorem half (m : ℕ) :
    (m.factorial : ℝ) * (∏ i ∈ range m, ((i:ℝ)+1/2)) =
      ((2*m).factorial : ℝ)/4^m := by
  exact MarkedLaw.half m

theorem bicyclic (m : ℕ) :
    Real.sqrt (2/3) * ((5:ℝ)/24)^m /
      (3^m * ((m.factorial : ℝ) * ∏ i ∈ range m, ((i:ℝ)+1/2))) =
      target m := by
  exact MarkedLaw.bicyclic m

end MarkedLawChallenge
