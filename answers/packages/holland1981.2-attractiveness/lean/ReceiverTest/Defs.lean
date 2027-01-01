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
