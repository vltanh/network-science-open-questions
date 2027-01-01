module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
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
The sample row consists of an adjacency array and the coupled Poisson column
counts. Diagonal entries of the adjacency array are ignored. The function
receiverGain takes twice the difference of the unrestricted and sender-only
likelihood suprema over real logits. A common shift of the columns can be
absorbed into the rows. The quadratic objective uses the exact covariance of
each dyad. The reference chiLaw k is the law of a sum of k independent
standard normal squares. The Kolmogorov distance is the supremum over real
cutoffs of the absolute difference between the distribution functions.

Above the logarithmic cutoff scoreEstimates requires a characteristic
function comparison of the quadratic score, a second moment bound for the
sum of extended remainders about its Poisson center and a negligible
residual in the likelihood expansion. The small-degree comparison uses a
coupling to the full square of Poisson cells. The conclusions graphThreshold
and graphCritical require the graph law and the dense score estimates.
The second component of their sample row may have any law.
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

open MeasureTheory ProbabilityTheory Filter

abbrev Digraph (n : ℕ) := Fin n → Fin n → Bool
abbrev Row (n : ℕ) := Digraph n × (Fin n → ℕ)
abbrev Odds := (n : ℕ) → Fin n → ℝ
abbrev Rows := (n : ℕ) → Measure (Row n)

def degree (x : Odds) (n : ℕ) := ∑ i, x n i

def comparable (x : Odds) (b : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    let q := degree x n / n
    0 < q ∧ q ≤ C ∧ c ≤ b n ∧ b n ≤ C ∧ ∀ i, c*q ≤ x n i ∧ x n i ≤ C*q

def arc {n : ℕ} (A : Digraph n) (i j : Fin n) : ℝ :=
  if i = j then 0 else if A i j then 1 else 0

def arcCount {n : ℕ} (A : Digraph n) := ∑ i, ∑ j, arc A i j

def expectedDegree {n : ℕ} (P : Measure (Row n)) :=
  (∫ ω, arcCount ω.1 ∂P) / n

def arcProb (x y b : ℝ) := x*(1+b*y)/(1+x+y+b*x*y)

def dyadWeight (x y b : ℝ) (u v : Bool) :=
  (if u then (if v then b*x*y else x) else (if v then y else 1)) / (1+x+y+b*x*y)

def poissonRow (n : ℕ) (d : ℝ) :=
  Measure.pi fun _ : Fin n => poissonMeasure d.toNNReal

def coupled (x : Odds) (b : ℕ → ℝ) (P : Rows) : Prop :=
  ∀ n, iIndepFun (fun e : {p : Fin n × Fin n // p.1 < p.2} => fun ω : Row n =>
    (ω.1 e.val.1 e.val.2, ω.1 e.val.2 e.val.1)) (P n) ∧
    (∀ i j, i ≠ j → ∀ u v : Bool,
      (P n).real {ω | ω.1 i j = u ∧ ω.1 j i = v} = dyadWeight (x n i) (x n j) (b n) u v) ∧
    (P n).map Prod.snd = poissonRow n (degree x n)

def fitLog {n : ℕ} (A : Digraph n) (u v : Fin n → ℝ) (ρ : ℝ) :=
  likelihood (fun i => ∑ j, arc A i j) (fun j => ∑ i, arc A i j)
    ((∑ i, ∑ j, arc A i j * arc A j i)/2)
    (fun i => Real.exp (u i)) (fun j => Real.exp (v j)) (Real.exp ρ)

def receiverGain {n : ℕ} (A : Digraph n) :=
  2*(sSup (Set.range (fun w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      fitLog A w.1 w.2.1 w.2.2)) -
    sSup (Set.range (fun w : (Fin n → ℝ) × ℝ => fitLog A w.1 0 w.2)))

def centeredArc {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (i j : Fin n) :=
  if i = j then 0 else arc A i j - arcProb (x i) (x j) b

def quadraticLog {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (A : Digraph n)
    (u v : Fin n → ℝ) :=
  let h := fun i j => u i + v j
  let p := fun i j => arcProb (x i) (x j) b
  2 * off (fun i j => centeredArc x b A i j * h i j) -
    off (fun i j =>
      let m := b*x i*x j / (1+x i+x j+b*x i*x j)
      p i j * (h i j)^2 + p j i * (h j i)^2 + 2*m*h i j*h j i -
        (p i j*h i j+p j i*h j i)^2) / 2

def quadraticScore {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) :=
  sSup (Set.range (fun w : (Fin n → ℝ) × (Fin n → ℝ) => quadraticLog x b A w.1 w.2)) -
    sSup (Set.range (fun u : Fin n → ℝ => quadraticLog x b A u 0))

def extendedRem (d z : ℝ) :=
  let u := max (-d/2) (min (d/2) z)
  rem d u + (2*Real.log ((d+u)/d) - 2*u/d)*(z-u) + (1/(d+u)-1/d)*(z-u)^2

def columnRemainder {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) :=
  let d := ∑ i, x i
  if d^3 ≤ (n:ℝ)^2 then ∑ j, extendedRem d (∑ i, centeredArc x b A i j) else 0

def devianceVariance (d : ℝ) := ∑' k : ℕ, prob d k * (D d k - phi d)^2

def poissonSum {n : ℕ} (d : ℝ) (Y : Fin n → ℕ) := ∑ j, D d (Y j)

def poissonGain {n : ℕ} (d : ℝ) (Y : Fin n → ℕ) :=
  poissonSum d Y - D (n*d) (∑ j, (Y j : ℝ))

def chiLaw (k : ℕ) :=
  (Measure.pi fun _ : Fin k => gaussianReal 0 1).map fun z => ∑ j, (z j)^2

def normalCDF (t : ℝ) := (gaussianReal 0 1).real (Set.Iic t)

def chiCDF (k : ℕ) (t : ℝ) := (chiLaw k).real (Set.Iic t)

def receiverCDF {n : ℕ} (P : Measure (Row n)) (t : ℝ) :=
  P.real {ω | receiverGain ω.1 ≤ t}

def kolmogorov (F G : ℝ → ℝ) := ⨆ t : ℝ, |F t - G t|

def scoreEstimates (x : Odds) (b : ℕ → ℝ) (P : Rows) : Prop :=
  (∀ t : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
    ‖charFun ((P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n)) t -
      charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t‖ ≤ C/Real.sqrt (degree x n)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
    (∫ ω, (columnRemainder (x n) (b n) ω.1 - n*(phi (degree x n)-1))^2 ∂P n)
      ≤ C*n/Real.sqrt (degree x n)) ∧
  (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
    (P n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - quadraticScore (x n) (b n) ω.1 -
      columnRemainder (x n) (b n) ω.1|} < ε)

def couplingEstimate (x : Odds) (P : Rows) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    degree x n < Real.log n ^ 10 → M ≤ n * degree x n →
    (P n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - poissonGain (degree x n) ω.2|} < ε

def mutualCount {n : ℕ} (A : Digraph n) := (∑ i, ∑ j, arc A i j * arc A j i)/2

def columnTotals {n : ℕ} (A : Digraph n) (j : Fin n) : ℕ :=
  ∑ i, if i = j then 0 else if A i j then 1 else 0

def validMargin {n : ℕ} (A : Digraph n) (Δ : ℝ) : Prop :=
  ∀ i, (∑ j, arc A i j) ≤ Δ ∧ (∑ j, arc A j i) ≤ Δ

def graphNull (x : Odds) (b : ℕ → ℝ) (P : Rows) : Prop :=
  ∀ n, iIndepFun (fun e : {p : Fin n × Fin n // p.1 < p.2} => fun ω : Row n =>
    (ω.1 e.val.1 e.val.2, ω.1 e.val.2 e.val.1)) (P n) ∧
    ∀ i j, i ≠ j → ∀ u v : Bool,
      (P n).real {ω | ω.1 i j = u ∧ ω.1 j i = v} = dyadWeight (x n i) (x n j) (b n) u v

abbrev CellRow (n : ℕ) := Digraph n × (Fin n × Fin n → ℕ)
abbrev CellRows := (n : ℕ) → Measure (CellRow n)

def aggregate (R : CellRows) : Rows := fun n =>
  (R n).map fun ω => (ω.1, fun j => ∑ i, ω.2 (i,j))

def cellError {n : ℕ} (ω : CellRow n) :=
  ∑ i, ∑ j, |arc ω.1 i j - ω.2 (i,j)|

def cellBounds (x : Odds) (b : ℕ → ℝ) (R : CellRows) : Prop :=
  coupled x b (aggregate R) ∧
  (∀ n, (R n).map Prod.snd =
    Measure.pi fun ij : Fin n × Fin n => poissonMeasure (x n ij.1).toNNReal) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ n, Integrable cellError (R n) ∧
    (∫ ω, cellError ω ∂R n) ≤ C * (degree x n + degree x n ^ 2)

def countMoment (d : ℝ) := phi d / 2 + d * Real.log d

def projectedVariance (d : ℝ) := devianceVariance d - d * (deriv phi d)^2

def poissonResidual {n : ℕ} (d : ℝ) (Y : Fin n → ℕ) :=
  poissonSum d Y - n * phi d - deriv phi d * ((∑ j, (Y j : ℝ)) - n*d)

def sampleDegree {n : ℕ} (A : Digraph n) := arcCount A / n

def pluginDiff {n : ℕ} (A : Digraph n) := receiverGain A - n * phi (sampleDegree A)

def pluginZ {n : ℕ} (A : Digraph n) :=
  if arcCount A = 0 then 0 else pluginDiff A / (Real.sqrt n * Real.sqrt (projectedVariance (sampleDegree A)))

def knownZ {n : ℕ} (d : ℝ) (A : Digraph n) :=
  (receiverGain A - n * phi d) / (Real.sqrt n * Real.sqrt (devianceVariance d))

def matchingShift (k : ℕ) :=
  2*(k:ℝ) + 2*k*((k:ℝ)-1)*Real.log (1-1/(k:ℝ))

def collisionShift (a : ℝ) (k : ℕ) :=
  1 + 4*Real.log 2*((k:ℝ)-a/2)

def incidenceExcess {n : ℕ} (A : Digraph n) :=
  ∑ i, let d := ∑ j, (arc A i j + arc A j i)
       d * (d-1)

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

open MeasureTheory ProbabilityTheory Filter Topology

theorem finiteGain {n : ℕ} (A : Digraph n) (hn : 0 < n) :
    0 ≤ receiverGain A ∧ receiverGain A ≤ 4*arcCount A*Real.log n + 2 := by sorry

theorem degreeFormula (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hl : coupled x b P) (n : ℕ) :
    expectedDegree (P n) = off (fun i j => arcProb (x n i) (x n j) (b n)) / n := by sorry

theorem degreeComparison (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      degree x n ≤ C * expectedDegree (P n) ∧ expectedDegree (P n) ≤ C * degree x n ∧
      |expectedDegree (P n) - degree x n| ≤ C * (degree x n + degree x n ^ 2) / n := by sorry

theorem devianceTaylor (y d : ℝ) (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ D d y ∧ D d y ≤ 2*(y-d)^2/d ∧ |D d y - (y-d)^2/d| ≤ 2*|y-d|^3/d^2 := by sorry

theorem varianceLimits :
    (∀ d, 0 < d → 0 < devianceVariance d) ∧ ContinuousOn devianceVariance (Set.Ioi 0) ∧
      Tendsto devianceVariance atTop (𝓝 2) := by sorry

theorem chiNormal :
    Tendsto (fun n : ℕ => kolmogorov (fun t => chiCDF (n-1) (n + Real.sqrt n*t))
      (fun t => normalCDF (t/Real.sqrt 2))) atTop (𝓝 0) := by sorry

theorem independentNormal (m : ℕ → ℕ) (d : ℕ → ℝ) (v : ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ d i)
    (hv : 0 < v) (hl : Tendsto (fun i => devianceVariance (d i)) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y ≤ m i * phi (d i) + Real.sqrt (m i)*t})
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by sorry

theorem receiverNormal (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov
      (fun t => receiverCDF (P (k i)) (k i * phi (degree x (k i)) + Real.sqrt (k i)*t))
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by sorry

theorem vanishingDegree (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P (k i)).real {ω | ε*k i < |receiverGain ω.1|}) atTop (𝓝 0) := by sorry

theorem receiverThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by sorry

theorem criticalLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by sorry

theorem balanceForbidden {n : ℕ} (F : Fin n → Fin n → Prop)
    (u v : Fin n → ℝ) (T h : ℝ) (hh : 0 < h) (ht : 12*h ≤ T)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (su : ∑ i, u i = T) (sv : ∑ j, v j = T)
    (hf : ∀ i, (∑ j, if F i j then v j else 0) ≤ h)
    (hg : ∀ j, (∑ i, if F i j then u i else 0) ≤ h) :
    ∃ y : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, y i j = u i) ∧ (∀ j, ∑ i, y i j = v j) ∧
      (∀ i j, 0 ≤ y i j) ∧ (∀ i j, F i j → y i j = 0) ∧
      ∀ i j, ¬ F i j →
        |y i j - u i*v j/T| ≤ 4*h/T * (u i*v j/T) := by sorry

theorem fixedMutual {n : ℕ} (A : Digraph n) (hn : 0 < n) (Δ d : ℝ)
    (hΔ : validMargin A Δ) (hd : 0 < d) :
    |receiverGain A - poissonGain d (columnTotals A)| ≤
      48*((1+Δ)^2 + mutualCount A)*(1+Real.log n) := by sorry

theorem poissonCoupling (x : Odds) (b : ℕ → ℝ) (hc : comparable x b) :
    ∃ R : CellRows, (∀ n, IsProbabilityMeasure (R n)) ∧ cellBounds x b R := by sorry

theorem sparseEstimate (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R) :
    couplingEstimate x (aggregate R) := by sorry

theorem graphThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by sorry

theorem graphCritical (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by sorry

theorem cubicMoment {E S Ω : Type} [Fintype E] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : E → Ω → S)
    (p : E → S → ℝ) (H : E × S → E × S → ℝ) (a : ℝ)
    (hm : ∀ e, Measurable (X e)) (hi : iIndepFun X μ)
    (hl : ∀ e s, μ.real {ω | X e ω = s} = p e s)
    (hp : ∀ e s, 0 ≤ p e s) (h₁ : ∀ e, ∑ s, p e s = 1)
    (hs : ∀ i j, H i j = H j i) (hc : ∀ i e, ∑ s, p e s * H i (e,s) = 0)
    (hr : ∀ i k, (∑ j : E × S, p j.1 j.2 * H i j * H k j) = H i k)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : ∀ i j, |H i j| ≤ a) :
    let F := fun (i : E × S) (ω : Ω) => ∑ e, H i (e,X e ω)
    let V := fun ω => ∑ i : E × S, p i.1 i.2 * F i ω ^ 3
    let T := ∑ i : E × S, p i.1 i.2 * H i i
    (∫ ω, V ω ^ 2 ∂μ) ≤ 300 * (a*T) + (a*T)^2 := by sorry

theorem scoreCharacteristic (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      ‖charFun ((P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n)) t -
        charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t‖ ≤ C/Real.sqrt (degree x n) := by sorry

theorem columnCentering (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (∫ ω, (columnRemainder (x n) (b n) ω.1 - n*(phi (degree x n)-1))^2 ∂P n)
        ≤ C*n/Real.sqrt (degree x n) := by sorry

theorem likelihoodExpansion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (P n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - quadraticScore (x n) (b n) ω.1 -
        columnRemainder (x n) (b n) ω.1|} < ε := by sorry

theorem scoreBounds (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    scoreEstimates x b P := by sorry

theorem wilksCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by sorry

theorem criticalWindow (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by sorry

theorem projectedMoments (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ))) (countMoment d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d) * ((k:ℝ)-d)) (d*deriv phi d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d - deriv phi d*((k:ℝ)-d))^2)
      (projectedVariance d) ∧ 0 < projectedVariance d := by sorry

theorem projectedLimits :
    ContinuousOn (deriv phi) (Set.Ioi 0) ∧
    ContinuousOn projectedVariance (Set.Ioi 0) ∧
    Tendsto projectedVariance atTop (𝓝 2) ∧
    Tendsto (fun d => projectedVariance d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (8*(Real.log 2)^2)) ∧
    Tendsto (fun d => devianceVariance d / (d*(Real.log d)^2)) (𝓝[>] (0:ℝ)) (𝓝 4) ∧
    Tendsto (fun d => countMoment d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)) ∧
    Tendsto (fun d => deriv countMoment d / d) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.log 2)) := by sorry

theorem poissonKnownNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hlim : Tendsto d atTop (𝓝 0))
    (hg : Tendsto (fun i => (m i:ℝ)*d i) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y - m i * phi (d i) ≤
        Real.sqrt (m i) * Real.sqrt (devianceVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by sorry

theorem poissonProjectedNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (a : ℝ) (ha : 0 ≤ a) (hlim : Tendsto d atTop (𝓝 a))
    (hg : Tendsto (fun i => (m i:ℝ)*d i^2) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonResidual (d i) Y ≤
        Real.sqrt (m i) * Real.sqrt (projectedVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by sorry

theorem isolateCorrection (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (A : Digraph n),
      1 ≤ η * arcCount A → arcCount A ≤ η * n → mutualCount A = 0 →
      incidenceExcess A ≤ η * arcCount A →
      ∀ d : ℝ, 0 < d → |receiverGain A - poissonGain d (columnTotals A) - 1| ≤ ε := by sorry

theorem matchingLimit (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Digraph n, arcCount A = k → incidenceExcess A = 0 →
      |pluginDiff A - matchingShift k| ≤ ε := by sorry

theorem knownCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | knownZ (degree x n) ω.1 ≤ t})
      normalCDF) atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n) atTop atTop := by sorry

theorem pluginCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop atTop := by sorry

theorem collisionLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hN : Tendsto (fun n : ℕ => n * degree x n) atTop atTop)
    (hh : Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a), inferInstance⟩ : ProbabilityMeasure ℝ)) := by sorry

theorem matchingLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hh : Tendsto (fun n : ℕ => n * degree x n) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure a.toNNReal).map matchingShift, inferInstance⟩ : ProbabilityMeasure ℝ)) := by sorry

end ReceiverTestChallenge
