module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
namespace CycleVariance

def proportional {J : Type} (x y : J → ℝ) : Prop :=
  ∀ a b, x a * y b = x b * y a

def channels {I J : Type} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (r : ℝ) :=
  ∏ i, ∏ j, (1-r*f i*g j)

def profile {I : Type} [Fintype I] (f : I → ℝ) (k : ℕ) :=
  ∑ i, (f i)^k

def likelihood (m x : ℝ) (k : ℕ) := Real.exp (-m*x) * (1+x)^k

def mass (m : ℝ) (k : ℕ) := Real.exp (-m) * m^k / k.factorial

end CycleVariance
-- END SHARED DEFINITIONS

open CycleVariance
open scoped Classical

namespace CycleVarianceChallenge

theorem pairing {A P : Type} [Fintype A] [Fintype P]
    (w : A → ℝ) (ok : P → A → ℝ) :
    (∑ a, ∑ b, w a * w b * ∑ p, ok p a * ok p b) =
    ∑ p, (∑ a, w a * ok p a)^2 := by sorry

theorem rows {A I J : Type} [Fintype A] (w v : A → ℝ) (x : I → J → ℝ) (inWord : A → I → Prop)
    (hw : ∀ a, 0 ≤ w a) (hu : ∑ a, w a ≤ 1) (hv : ∀ a, |v a| ≤ 1)
    (hn : ∀ i, ∃ j, x i j ≠ 0)
    (hcol : ∀ a, |v a| = 1 → ∀ i j, inWord a i → inWord a j →
      proportional (x i) (x j))
    (hc : ∀ p : I → Prop, (∀ a, 0 < w a → ∀ i j, inWord a i → inWord a j →
      p i → p j) → ∀ i j, p i → p j) :
    |∑ a, w a * v a| ≤ 1 ∧
    (|∑ a, w a * v a| = 1 → (∑ a, w a) = 1 ∧ ∀ i j, proportional (x i) (x j)) := by sorry

theorem lowerChannel {A I : Type} [Fintype A] [Fintype I]
    (p : A → ℝ) (x : A → I → ℝ) (r m : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hd : (Fintype.card I : ℝ) = r+1)
    (hr : 1 < r) (hv : ∀ i, ∑ a, p a * (x a i)^2 = 1)
    (hm : ∀ i j, i ≠ j → ∑ a, p a * x a i * x a j = m) :
    -1 ≤ r*m := by sorry

theorem stable (r a b : ℝ) (hr : 1 < r) (ha : |r*a| ≤ 1)
    (hb : |r*b| ≤ 1) :
    |r*a*b| ≤ 1/r ∧ 0 < 1-r*a*b := by sorry

theorem absorb (u v a b t c g z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (ha : a^2 ≤ g*u) (hb : b^2 ≤ g*v)
    (hs : g*t ≤ 1) (hz : z ≤ -u-v+|a*b| * t-c*t^2) :
    z ≤ -(u+v)/2-c*t^2 := by sorry

theorem logKernel {I J : Type} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (r : ℝ) (hr : 1 < r)
    (hf : ∀ i, |r*f i| ≤ 1) (hg : ∀ j, |r*g j| ≤ 1) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) *
      profile f (k+1) * profile g (k+1)) (-Real.log (channels f g r)/2) := by sorry

theorem poisson (m x y : ℝ) :
    HasSum (fun k : ℕ => mass m k * likelihood m x k * likelihood m y k)
      (Real.exp (m*x*y)) := by sorry

theorem fixedChannel {I : Type} [Fintype I] (s z : I → ℝ) (r : ℝ)
    (h : ∑ i, s i * z i = 0) (i : I) :
    ∑ j, (((r+1)*s i*s j - if i = j then 1 else 0)/r) * z j = -z i/r := by sorry

theorem hamilton (r : ℝ) (hr : 1 < r) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) *
      (((-1 : ℝ)^(k+1)-1)/r^(k+1))^2) (Real.log ((r+1)/(r-1))) := by sorry

theorem shared (b p t : ℝ) (hp : 2*b < p-1) (ht : 0 ≤ t) (hb : t ≤ b) :
    0 ≤ 2*(b-t)/(p-1-2*t) ∧ 2*(b-t)/(p-1-2*t) ≤ 2*b/(p-1) := by sorry

theorem residual {I : Type} [Fintype I] (w Y C h : I → ℝ)
    (hc : ∀ f : ℝ → ℝ, ∑ i, w i * C i * f (h i) = 0)
    (hw : ∀ i, 0 ≤ w i) (g : ℝ → ℝ) :
    (∑ i, w i * C i * Y i)^2 ≤
      (∑ i, w i * C i^2) * (∑ i, w i * (Y i - g (h i))^2) := by sorry

theorem predict {I : Type} [Fintype I] (w f Y h : I → ℝ)
    (hc : ∀ g : ℝ → ℝ, ∑ i, w i * (Y i - f i) * g (h i) = 0)
    (hf : ∃ g : ℝ → ℝ, ∀ i, f i = g (h i)) (g : ℝ → ℝ) :
    (∑ i, w i * (Y i - g (h i))^2) =
    (∑ i, w i * (Y i - f i)^2) + ∑ i, w i * (f i - g (h i))^2 := by sorry

end CycleVarianceChallenge
