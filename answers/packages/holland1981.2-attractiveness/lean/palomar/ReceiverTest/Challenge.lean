module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

/-!
# Testing receiver effects under fitted reciprocity

The array energy uses a complete square. The loop correction removes the
diagonal. The function D is the Poisson deviance with zero contribution from
the term y log y at y = 0. The Poisson weights define the exact center phi.
The full-square objective has row factors r and column factors t normalized to
sum to the order. Zero margins allow zero factors. The dyad correction uses
ordered pairs off the diagonal, with a factor of one half in the log partition.

The odds of arc ij given no reverse arc are r i times t j. The common
reciprocity factor is a.
Row and column totals u and v, together with the mutual count M, are the
sufficient statistics. The transport formula matches the prescribed margins
without loops. Trial dyad probabilities with these means give the likelihood
bound for every positive choice of the fitted parameters.

The Poisson series determines the unique positive crossing of level one and
gives explicit error bounds on the bias and its derivative.
The normal comparison specifies both approximation errors. Applying it to
the fitted likelihood requires the probabilistic estimates in the paper.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ReceiverTest

def totalSq {V : Type} [Fintype V] (x : V → ℝ) := ∑ i, (x i)^2

def energy {V : Type} [Fintype V] (a b : V → ℝ) :=
  ∑ i, ∑ j, (a i + b j)^2

def loss (p q r s a b c : ℝ) :=
  p*c^2 + q*(a+c)^2 + r*(b+c)^2 + s*(1-a-b-c)^2

def D (d y : ℝ) := 2*(y*Real.log (y/d)-y+d)

def rem (d z : ℝ) := D d (d+z) - z^2/d

def spread {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :=
  (∑ j, D d (d+z j)) - D (Fintype.card V*d) (Fintype.card V*d+∑ j, z j)

def mass {V : Type} [Fintype V] (p X : V → ℝ) (t : ℝ) :=
  ∑ i, if X i ≤ t then p i else 0

def crossing (t : ℝ) :=
  if t < 1 then 1/t - 1/(-Real.log (1-t)) else 1/t

def available {V : Type} (u r : V → ℝ) : Prop :=
  ∀ i, 0 ≤ r i ∧ (0 < u i → 0 < r i)

def objective {V : Type} [Fintype V] (u v r t : V → ℝ) : ℝ :=
  (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) - (∑ i, r i) * (∑ j, t j)

def prob (d : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-d) * d^k / (Nat.factorial k : ℝ)

def phi (d : ℝ) := ∑' k : ℕ, prob d k * D d k

def off {V : Type} [Fintype V] (f : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

def dyadGap {V : Type} [Fintype V] (w : V → V → ℝ) (a : ℝ) :=
  (∑ i, ∑ j, w i j) -
    off (fun i j => Real.log (1 + w i j + w j i + a * w i j * w j i)) / 2

def cdfError (F G : ℝ → ℝ) (ε : ℝ) : Prop := ∀ x, |F x - G x| ≤ ε

def diagonalCost {V : Type} [Fintype V] (t s : V → ℝ) :=
  ∑ i, t i * s i / (1 - t i - s i)

def redistribute {V : Type} [Fintype V] (t s : V → ℝ) (i j : V) :=
  (1 + s i / (1-t i-s i) + t j / (1-t j-s j)) / (1 + diagonalCost t s)

def transport {V : Type} [Fintype V] (N : ℝ) (t s : V → ℝ) (i j : V) :=
  if i = j then 0 else N * t i * s j * redistribute t s i j

def likelihood {V : Type} [Fintype V] (u v : V → ℝ) (M : ℝ) (r t : V → ℝ) (a : ℝ) :=
  (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) + M * Real.log a -
  off (fun i j => Real.log (1 + r i*t j + r j*t i + a*(r i*t j)*(r j*t i))) / 2

def penalty (z w h k b : ℝ) :=
  let u := z*h
  let v := w*k
  z*(h-1)^2 + w*(k-1)^2 + b*u*v * (1 + Real.log b) + (u+v)^2/2 + (u+v)^3

end ReceiverTest
-- END SHARED DEFINITIONS

open ReceiverTest
open scoped Classical

namespace ReceiverTestChallenge

theorem full {V : Type} [Fintype V] (a b : V → ℝ) (hb : ∑ j, b j = 0) :
    energy a b = Fintype.card V * (totalSq a + totalSq b) := by sorry

theorem loops {V : Type} [Fintype V] (a b : V → ℝ) :
    totalSq (fun i => a i + b i) ≤ 2 * (totalSq a + totalSq b) := by sorry

theorem interaction (p q r s m a b c : ℝ) (hm : 0 ≤ m)
    (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s) :
    m / 4 ≤ loss p q r s a b c := by sorry

theorem profile (u t a : ℝ) (ha : 0 < a) :
    2*u*t - a*t^2 ≤ u^2/a := by sorry

theorem equalityGain {V : Type} [Fintype V] (d m : ℝ) (v : V → ℝ)
    (hd : 0 < d) (hm : 0 < m) (hv : ∑ j, v j = Fintype.card V*m)
    (hn : 0 < Fintype.card V) :
    (∑ j, D d (v j)) - D (Fintype.card V*d) (∑ j, v j) = ∑ j, D m (v j) := by sorry

theorem quadratic {V : Type} [Fintype V] (z : V → ℝ) (d : ℝ)
    (hn : 0 < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    (∑ i, (z i - t/n)^2 / d) = (∑ i, (z i)^2 / d) - t^2/(n*d) := by sorry

theorem residual {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    spread d z - ((∑ j, (z j)^2 / d) - t^2/(n*d)) =
      (∑ j, rem d (z j)) - rem (n*d) t := by sorry

theorem envelope (b u v w M R : ℝ) (h₁ : |2*b-u| ≤ R)
    (h₂ : |u-v| ≤ M) (h₃ : w = -2*b + v) :
    |w| ≤ M + R := by sorry

theorem jump (p q a b x L E : ℝ) (hp : 0 ≤ p) (hq : |p-q| ≤ x)
    (ha : |a-b| ≤ E) (hb : |b| ≤ L) :
    |p*a-q*b| ≤ p*E+x*L := by sorry

theorem marginProxy {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    let x := fun i j => u i * v j / m
    (∑ i, ∑ j, if i = j then 0 else x i j * x j i) =
      ((∑ i, u i * v i)/m)^2 - ∑ i, (u i*v i/m)^2 := by sorry

theorem fixedMargins {V : Type} [Fintype V] (u v : V → ℝ) (x : V → V → ℝ)
    (k : ℝ) (hm : ∑ i, u i = ∑ j, v j) (hp : 0 < ∑ i, u i)
    (hr : ∀ i, ∑ j, x i j = u i) (hc : ∀ j, ∑ i, x i j = k * v j) :
    k = 1 := by sorry

theorem projected (s c d a : ℝ) (hd : 0 < d) :
    s - c^2/d ≤ s - 2*a*c + a^2*d ∧
    s - 2*(c/d)*c + (c/d)^2*d = s - c^2/d := by sorry

theorem kernel (t : ℝ) (ht : 0 < t)
    (h : t < 1 → 2*t/(2-t) < -Real.log (1-t)) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by sorry

theorem endpoints (u v : ℝ)
    (hu : u ≤ 2*(9/20)*(799/1000 + 9/20*(6932/10000)))
    (hv : 693/1000 + 606/1000*((1/2+1/24)*(693/1000)+109/800) ≤ v) :
    u < 1 ∧ 1 < v := by sorry

theorem tangent (d y : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hy : 2 ≤ y) (hl : Real.log (2/d) ≤ 3/2) :
    D d y - 1 ≤ y*(y-1) := by sorry

theorem deviation (y : ℝ) :
    (y*(y-1))^2 =
      y*(y-1)*(y-2)*(y-3)+4*y*(y-1)*(y-2)+2*y*(y-1) := by sorry

theorem mismatch (d v : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hv : v ≤ 4/9+d^4+4*d^3+2*d^2) :
    v < 2 := by sorry

theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |mass μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |mass μ Y r - F r| ≤ |d| + ε + η := by sorry

theorem poissonFit {V : Type} [Fintype V] (u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i, u i = ∑ i, v i) (hp : 0 < ∑ i, u i) :
    let n : ℝ := Fintype.card V
    let N := ∑ i, u i
    let R := fun i => u i / n
    let S := fun j => v j / (N/n)
    let O := fun _ : V => (1 : ℝ)
    available u R ∧ available v S ∧ ∑ j, S j = n ∧
    (∀ r, available u r → objective u v r O ≤ objective u v R O) ∧
    (∀ r t, available u r → available v t → (∑ j, t j) = n →
      objective u v r t ≤ objective u v R S) ∧
    2 * (objective u v R S - objective u v R O) = ∑ j, D (N/n) (v j) := by sorry

theorem strictKernel (t : ℝ) (ht : 0 < t) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by sorry

theorem poissonMean (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k) 1 ∧
    HasSum (fun k : ℕ => prob d k * D d k) (phi d) ∧
    Summable (fun k : ℕ => prob d k * Real.log (k+1)) ∧
    phi d = 2*d*((∑' k : ℕ, prob d k * Real.log (k+1)) - Real.log d) := by sorry

theorem poissonEndpoints : phi (9/20) < 1 ∧ 1 < phi (1/2) := by sorry

theorem poissonSlope :
    DifferentiableOn ℝ phi (Set.Ioi 0) ∧
    StrictAntiOn (fun d => d^2 * Real.exp d * deriv (fun t => (phi t - 1)/(2*t)) d)
      (Set.Ioi 0) := by sorry

theorem poissonUnique :
    ∃ d : ℝ, 9/20 < d ∧ d < 1/2 ∧ phi d = 1 ∧ 0 < deriv phi d ∧
      (∀ x : ℝ, 0 < x → (phi x = 1 ↔ x = d)) ∧
      (∀ x : ℝ, 0 < x → x < d → phi x < 1) ∧
      (∀ x : ℝ, d < x → 1 < phi x) := by sorry

theorem poissonVanish :
    (∀ d : ℝ, 0 < d → |(phi d - 1)/(2*d)| ≤ 1/(2*d)) ∧
    Filter.Tendsto (fun d => (phi d - 1)/(2*d)) Filter.atTop (nhds 0) := by sorry

theorem poissonExpansion (d : ℝ) (hd : 0 < d) :
    |phi d - 1 - 1/(6*d)| ≤ 2/d^2 ∧
    |deriv phi d + 1/(6*d^2)| ≤ 8/d^3 := by sorry

theorem poissonMismatch (d : ℝ) (hl : 9/20 ≤ d) (hu : d ≤ 1/2) :
    Summable (fun k : ℕ => prob d k * (D d k - 1)^2) ∧
    Summable (fun k : ℕ => prob d k * (D d k - phi d)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - phi d)^2) ≤
      (∑' k : ℕ, prob d k * (D d k - 1)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - 1)^2) < 2 := by sorry

theorem normalDistance (P F G : ℝ → ℝ) (c a ε η : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : cdfError F (fun x => P (x-a)) ε) (hg : cdfError G P η) :
    cdfError F G (2*P (a/2)-1 + ε + η) ∧
    2*P (a/2)-1 - ε - η ≤ |F (a/2) - G (a/2)| := by sorry

theorem normalThreshold (P : ℝ → ℝ) (F G : ℕ → ℝ → ℝ) (c : ℝ)
    (a ε η : ℕ → ℝ) (hc : 0 < c) (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : ∀ n, cdfError (F n) (fun x => P (x-a n)) (ε n))
    (hg : ∀ n, cdfError (G n) P (η n))
    (he : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hn : Filter.Tendsto η Filter.atTop (nhds 0)) :
    (∀ δ > 0, ∀ᶠ n in Filter.atTop, cdfError (F n) (G n) δ) ↔
      Filter.Tendsto a Filter.atTop (nhds 0) := by sorry

theorem logBracket (x : ℝ) (hx : 0 ≤ x) :
    x - x^2/2 ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ x - x^2/2 + x^3/3 := by sorry

theorem correction {V : Type} [Fintype V] (w : V → V → ℝ) (a δ : ℝ)
    (ha : 0 ≤ a) (hua : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ δ) :
    |dyadGap w a - (∑ i, w i i) - off (fun i j => w i j ^ 2)/2 -
        (1-a) * off (fun i j => w i j * w j i) / 2| ≤
      12 * δ * off (fun i j => w i j ^ 2) := by sorry

theorem productSquares {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    (∑ i, ∑ j, (u i * v j / m)^2) =
      ((∑ i, (u i)^2)/m) * ((∑ j, (v j)^2)/m) := by sorry

theorem collisionGain {V : Type} [Fintype V] (v : V → ℕ) (μ : ℝ)
    (hn : 0 < Fintype.card V) (hp : 0 < ∑ i, v i) (hs : ∀ j, v j ≤ 2) :
    let n : ℝ := Fintype.card V
    let m := (∑ i, (v i : ℝ)) / n
    (∑ j, D m (v j)) - n * (2 * (μ - m * Real.log m)) =
      4 * Real.log 2 * (#{j | v j = 2} : ℝ) - 2 * n * μ := by sorry

theorem loopless {V : Type} [Fintype V] (N q : ℝ) (t s : V → ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 1/4) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ q)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ q) (nt : ∑ i, t i = 1) (ns : ∑ i, s i = 1) :
    (∀ i, transport N t s i i = 0) ∧
    (∀ i, (∑ j, transport N t s i j) = N*t i) ∧
    (∀ j, (∑ i, transport N t s i j) = N*s j) ∧
    (∀ i j, 1 - 2*q ≤ redistribute t s i j ∧ redistribute t s i j ≤ 1 + 4*q) := by sorry

theorem compareFit {V : Type} [Fintype V] (u v : V → ℝ) (M : ℝ) (r t : V → ℝ) (a : ℝ) :
    likelihood u v M r t a =
      objective u v r t + M*Real.log a + dyadGap (fun i j => r i*t j) a ∧
    ((∀ i, 0 ≤ r i) → (∀ j, 0 ≤ t j) →
      objective u v r t ≤ likelihood u v M r t 1) := by sorry

theorem entropy (z w h k b x y a : ℝ)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hu : z*h+w*k ≤ 1/2) (hm : b*(z*h) ≤ 1) (hn : b*(w*k) ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    let u := z*h
    let v := w*k
    u*Real.log x + v*Real.log y + b*u*v*Real.log a - Real.log (1+x+y+a*x*y) ≤
      u*Real.log z + v*Real.log w - z - w + penalty z w h k b := by sorry

theorem likelihoodUpper {V : Type} [Fintype V]
    (u v R S : V → ℝ) (H : V → V → ℝ) (b M : ℝ)
    (hr : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ S i) (hh : ∀ i j, 0 ≤ H i j)
    (hb : 0 ≤ b)
    (r t : V → ℝ) (a : ℝ) (hp : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    let z := fun i j => R i*S j
    let y := fun i j => z i j * H i j
    (∀ i, (∑ j, if i = j then 0 else y i j) = u i) →
    (∀ j, (∑ i, if i = j then 0 else y i j) = v j) →
    off (fun i j => b*y i j*y j i)/2 = M →
    (∀ i j, i ≠ j → y i j + y j i ≤ 1/2) →
    (∀ i j, i ≠ j → b*y i j ≤ 1) →
    likelihood u v M r t a ≤ objective u v R S + (∑ i, z i i) +
      off (fun i j => penalty (z i j) (z j i) (H i j) (H j i) b)/2 := by sorry

theorem logDifference (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    2*x/(2-x) < -Real.log (1-x) := by sorry

end ReceiverTestChallenge
