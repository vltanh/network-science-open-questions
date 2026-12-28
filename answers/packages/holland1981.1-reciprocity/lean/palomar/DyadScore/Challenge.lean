module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DyadScore

def variance (p : ℝ) := p * (1-p)

def innovation (p q a b x y : ℝ) :=
  a * (x-p) + b * (y-q) + (x-p) * (y-q)

/-- Mean under independent Bernoulli coordinates. -/
def dyad (p q : ℝ) (f : ℝ → ℝ → ℝ) :=
  (1-p)*(1-q)*f 0 0 + (1-p)*q*f 0 1 + p*(1-q)*f 1 0 + p*q*f 1 1

def bracket {V : Type} [Fintype V] (v f g : V → ℝ) :=
  ∑ i, v i * f i * g i

def dot {V : Type} [Fintype V] (f g : V → ℝ) :=
  ∑ i, f i * g i

/-- Mutual count or fitted mean for a list of ordered arcs with reversal σ. -/
def pairs {V : Type} [Fintype V] (σ : Equiv.Perm V) (p : V → ℝ) :=
  (∑ i, p i * p (σ i)) / 2

def band {V : Type} [Fintype V] (p Y : V → ℝ) (r : ℝ) :=
  ∑ i, if Y i ≤ r then p i else 0

/-- Population scale for the contrast between the same-type and mixed cells. -/
def scale (x y z : ℝ) := 4 / variance x + 8 / variance y + 4 / variance z

def contrast (x y z : ℝ) := (x + z - 2*y) / scale x y z

def bias (x y z : ℝ) :=
  2 * contrast x y z *
    ((y-x) / ((variance x + variance y)/2) + (y-z) / ((variance y + variance z)/2))

def information (x y z : ℝ) :=
  (contrast x y z)^2 * scale x y z +
    ((variance x)^2 + 2*(variance y)^2 + (variance z)^2) / 8

def gain (m a b : ℝ) := m * Real.log b - a * (b-1)

end DyadScore
-- END SHARED DEFINITIONS

open DyadScore
open scoped Classical

namespace DyadScoreChallenge

theorem moments (p q a b : ℝ) :
    dyad p q (innovation p q a b) = 0 ∧
    dyad p q (fun x y => (innovation p q a b x y)^2) =
      variance p * a^2 + variance q * b^2 + variance p * variance q := by sorry

theorem minimum {V : Type} [Fintype V] (v w h : V → ℝ)
    (hv : ∀ i, 0 ≤ v i) (ho : bracket v w h = 0) :
    bracket v w w ≤ bracket v (fun i => w i + h i) (fun i => w i + h i) := by sorry

theorem overlap {V : Type} [Fintype V] (u v c f : V → ℝ) (a b δ : ℝ)
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) (hc : ∑ i, c i = δ)
    (h₁ : ∀ i, c i ≤ u i) (h₂ : ∀ i, c i ≤ v i)
    (ha : ∀ i, a ≤ f i) (hb : ∀ i, f i ≤ b) :
    dot u f - dot v f ≤ (1-δ)*(b-a) := by sorry

theorem oscillations (A B M δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1)
    (hA : A ≤ 2*M + (1-δ)*B) (hB : B ≤ 2*M + (1-δ)*A) :
    A ≤ 2*M/δ ∧ B ≤ 2*M/δ := by sorry

theorem expansion {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (hs : Function.Involutive σ) (p z : V → ℝ) :
    pairs σ (fun i => p i + z i) =
      pairs σ p + dot (fun i => p (σ i)) z + pairs σ z := by sorry

theorem fitted {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (hs : Function.Involutive σ) (p x f w : V → ℝ)
    (hm : dot (fun i => p (σ i) - w i) (fun i => x i - f i) = 0) :
    dot w (fun i => x i - p i) + pairs σ (fun i => x i - p i)
        - (pairs σ x - pairs σ f) =
      dot w (fun i => f i - p i) + pairs σ (fun i => f i - p i) := by sorry

theorem remainder {V : Type} [Fintype V] (σ : Equiv.Perm V)
    (v w z a u t : V → ℝ) (C D : ℝ) (ho : bracket v w z = 0)
    (hc : ∀ i, |w i * (u i - v i*z i - a i)| ≤ C)
    (hd : ∀ i, |u i * u (σ i) - t i * t (σ i)| ≤ D) :
    |dot w u + pairs σ u - (dot w a + pairs σ t)| ≤
      Fintype.card V * (C + D/2) := by sorry

theorem trace {V Ω : Type} [Fintype V] [Fintype Ω] (σ : Equiv.Perm V)
    (μ : Ω → ℝ) (X : Ω → V → ℝ) (a v : V → ℝ) (L : V → V → ℝ)
    (hc : ∀ i j, ∑ s, μ s * (X s i * X s j) = L i j) :
    (∑ s, μ s * (dot a (fun i => (X s i)^2) +
      pairs σ (fun i => v i * X s i))) =
      (∑ i, a i * L i i) + (∑ i, v i * v (σ i) * L i (σ i))/2 := by sorry

theorem cancellation {V : Type} [Fintype V] (w v p h : V → ℝ)
    (ho : bracket v w h = 0) :
    (∑ i, w i * v i * (1 - 2*p i) * h i)/2 =
      -(∑ i, w i * v i * p i * h i) := by sorry

theorem squeeze (g : ℝ → ℝ) (u a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hm : g (u/b) ≤ g t)
    (hl : 2*u*(u/b) - b*(u/b)^2 ≤ 2*(g (u/b) - g 0))
    (hr : 2*(g t - g 0) ≤ 2*u*t - a*t^2) :
    u^2/b ≤ 2*(g t - g 0) ∧ 2*(g t - g 0) ≤ u^2/a := by sorry

theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |band μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |band μ Y r - F r| ≤ |d| + ε + η := by sorry

theorem exampleTypes :
    let x : ℝ := 1/16
    let y : ℝ := 1/4
    let z : ℝ := 5/8
    x/(1-x) * (z/(1-z)) = (y/(1-y))^2 ∧
    contrast x y z = 3/2048 ∧ bias x y z = -(1/1344) ∧
    information x y z = 8577/524288 ∧
    (bias x y z)^2 / information x y z = 128/3782457 := by sorry

theorem replication (B I K : ℝ) (hb : B ≠ 0) (hi : 0 < I) :
    ∃ k : ℕ, 0 < k ∧ K < B^2 / (I / k) := by sorry

theorem marginProxy {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    let x := fun i j => u i * v j / m
    (∑ i, ∑ j, if i = j then 0 else x i j * x j i) =
      ((∑ i, u i * v i)/m)^2 - ∑ i, (u i*v i/m)^2 := by sorry

theorem fixedMargins {V : Type} [Fintype V] (u v : V → ℝ) (x : V → V → ℝ)
    (k : ℝ) (hm : ∑ i, u i = ∑ j, v j) (hp : 0 < ∑ i, u i)
    (hr : ∀ i, ∑ j, x i j = u i) (hc : ∀ j, ∑ i, x i j = k * v j) :
    k = 1 := by sorry

theorem poisson (m a b : ℝ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    gain m a b ≤ gain m a (m/a) := by sorry

theorem zeroCount (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain 0 a b = a - a*b ∧ gain 0 a b ≤ a := by sorry

end DyadScoreChallenge
