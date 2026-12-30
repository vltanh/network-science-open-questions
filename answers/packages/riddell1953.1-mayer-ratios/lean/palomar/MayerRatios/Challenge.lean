module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic

@[expose] public section

/-!
# Mayer ratios, partition zeros and close packing

The bond is $-f$. Distances in one dimension use absolute value.
The packing estimates and pressure limits display their hypotheses.
-/

-- BEGIN SHARED DEFINITIONS
namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The per-edge allowance for descending to the next smaller scale. -/
def allowance (n : ℕ) : ℝ :=
  (6 * Real.log (n + 1 : ℝ) + 5) / n

/-- Cauchy product of ordinary coefficient sequences. -/
def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

open Finset MeasureTheory

abbrev Space (d : ℕ) := Fin d → ℝ

/-- Absolute Mayer function of a translation-invariant repulsive pair interaction. -/
structure Repulsive {d : ℕ} (f : Space d → ℝ) : Prop where
  meas : Measurable f
  integrable : Integrable f volume
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  even : ∀ x, f (-x) = f x
  pos : 0 < ∫ x, f x ∂volume

def mass {d : ℕ} (f : Space d → ℝ) : ℝ := ∫ x, f x ∂volume

/-- A labelled rooted tree. The root is none. Each edge leads from a label to its parent. -/
structure Tree (ι : Type) where
  parent : ι → Option ι
  depth : ι → ℕ
  step : ∀ i, depth i = (parent i).elim 0 depth + 1

namespace Tree

variable {ι : Type} {d : ℕ}

def level (t : Tree ι) (v : Option ι) := v.elim 0 t.depth

abbrev Draw (d : ℕ) := Space d × ℝ

/-- Displacement and independent continuous priority on a nonroot vertex. -/
def draw (f : Space d → ℝ) : Measure (Draw d) :=
  (volume.withDensity (fun u => ENNReal.ofReal (f u / mass f))).prod
    (volume.restrict (Set.Icc (0:ℝ) 1))

def sample (ι : Type) [Fintype ι] (f : Space d → ℝ) : Measure (ι → Draw d) :=
  Measure.pi fun _ => draw f

def climb (t : Tree ι) (z : ι → Draw d) : ℕ → Option ι → Space d
  | 0, _ => 0
  | _+1, none => 0
  | n+1, some i => climb t z n (t.parent i) + (z i).1

/-- Absolute positions determined by the edge displacements. -/
def point (t : Tree ι) (z : ι → Draw d) (i : Option ι) :=
  t.climb z (t.level i) i

def tag (z : ι → Draw d) (i : Option ι) := i.elim 0 (fun j => (z j).2)

/-- Same-level pairs and pairs whose shallower vertex outranks the parent.
A priority tie in one level has measure zero. -/
def pair (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) (i j : ι) : ℝ :=
  if i ≠ j ∧ t.depth i = t.depth j ∧ (z i).2 = (z j).2 then 0
  else if (t.depth i = t.depth j ∧ (z i).2 < (z j).2) ∨
    (t.depth i = t.depth j + 1 ∧ tag z (t.parent i) < (z j).2) then
      1 - f (t.point z (some i) - t.point z (some j))
  else 1

def weight [Fintype ι] (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  ∏ i, ∏ j, t.pair f z i j

def integralWeight [Fintype ι] (t : Tree ι) (f : Space d → ℝ) : ℝ :=
  ∫ z, t.weight f z ∂sample ι f

end Tree

/-- The positive rooted Penrose integral divided by the factorial of the nonroot count. -/
def rooted {d : ℕ} (f : Space d → ℝ) (n : ℕ) : ℝ :=
  (∑' t : Tree (Fin n), t.integralWeight f) / n.factorial

/-- Mayer coefficient of the pressure series, in the rooted tree representation. -/
def mayer {d : ℕ} (f : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (-mass f)^n * rooted f n / (n+1 : ℝ)

def growth {d : ℕ} (f : Space d → ℝ) : ℝ :=
  Real.exp (sSup {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = Real.log (rooted f n) / n})

def radius {d : ℕ} (f : Space d → ℝ) : ℝ := (mass f * growth f)⁻¹

variable {d : ℕ} {ι : Type}

/-- The root has position zero. -/
def pinned (x : ι → Space d) (v : Option ι) : Space d := v.elim 0 x

/-- The signed pair factor. Evenness makes the choice of endpoints immaterial. -/
def bondFactor (f : Space d → ℝ) (x : ι → Space d) (e : Sym2 (Option ι)) : ℝ :=
  -f (pinned x e.out.1 - pinned x e.out.2)

/-- Connected labelled simple graphs with the root labelled by none. -/
def connectedGraphs (ι : Type) [Fintype ι] : Finset (SimpleGraph (Option ι)) :=
  univ.filter (fun G => G.Connected)

/-- A product over undirected edges, each appearing once. -/
def graphKernel [Fintype ι] (f : Space d → ℝ) (G : SimpleGraph (Option ι))
    (x : ι → Space d) : ℝ := ∏ e ∈ G.edgeFinset, bondFactor f x e

/-- The connected graph sum on a pinned configuration. -/
def connectedKernel (ι : Type) [Fintype ι] (f : Space d → ℝ) (x : ι → Space d) : ℝ :=
  ∑ G ∈ connectedGraphs ι, graphKernel f G x

/-- Signed Mayer coefficients, normalized by the factorial of all labels. -/
def graphMayer (f : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x, connectedKernel (Fin n) f x ∂volume) / (n+1).factorial

/-- A weight on possible bonds to a distinguished test particle. -/
structure Gate {d : ℕ} (g : Space d → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le_one : ∀ x, g x ≤ 1

def stepSeries (u : ℕ → ℝ) (x : ℝ) := ∑' n, u n * x^n

/-- Absolute density coefficients before normalizing the displacement measure. -/
def raw {d : ℕ} (f : Space d → ℝ) (n : ℕ) := mass f ^ n * rooted f n

/-- Magnitude of the negative density, evaluated at the physical activity magnitude. -/
def densityAbs {d : ℕ} (f : Space d → ℝ) (y : ℝ) :=
  ∑' n, raw f n * y^(n+1)

/-- Linear interpolation of the pair interactions. -/
def blend {d : ℕ} (f g : Space d → ℝ) (t : ℝ) (x : Space d) :=
  f x + t * (g x - f x)

/-- The characteristic map for an extra interaction of mass H. -/
def shiftedPoint {d : ℕ} (f : Space d → ℝ) (H y : ℝ) :=
  y * Real.exp (-H * densityAbs f y)

/-- Supremum on the open activity interval. -/
def limitingRadius {d : ℕ} (f : Space d → ℝ) (H : ℝ) :=
  sSup (shiftedPoint f H '' Set.Ioo 0 (radius f))

/-- Integral of the squared autocorrelation. For even h the autocorrelation is h convolved with h. -/
def energy (h : Space d → ℝ) := ∫ x, (∫ y, h y * h (y + x))^2

def edgePressure (u : ℕ → ℝ) (x : ℝ) := ∑' n, u n * x^(n+1) / (n+1:ℝ)

/-- All pairs of distinct particles carry the physical Boltzmann factor. -/
def boltzmann [Fintype ι] (f : Space d → ℝ) (x : ι → Space d) :=
  ∏ e ∈ (⊤ : SimpleGraph ι).edgeFinset, (1 - f (x e.out.1 - x e.out.2))

def inside [Fintype ι] (D : Set (Space d)) (x : ι → Space d) : ℝ :=
  ∏ j, D.indicator (fun _ => (1:ℝ)) (x j)

/-- The grand partition coefficients in a finite region. -/
def gasCoeff (f : Space d → ℝ) (D : Set (Space d)) (n : ℕ) :=
  (∫ x : Fin n → Space d, inside D x * boltzmann f x) / n.factorial

def gasSum (f : Space d → ℝ) (D : Set (Space d)) (z : ℂ) :=
  ∑' n, (gasCoeff f D n : ℂ) * z^n

/-- Connected coefficient before dividing by the region volume. -/
def clusterCoeff (f : Space d → ℝ) (D : Set (Space d)) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x : Option (Fin n) → Space d, inside D x *
      connectedKernel (Fin n) f (fun j => x (some j) - x none)) / (n+1).factorial

def clusterSum (f : Space d → ℝ) (D : Set (Space d)) (z : ℂ) :=
  ∑' n, (clusterCoeff f D n : ℂ) * z^n

/-- Cubes with side length N, based at the origin. -/
def cube (d N : ℕ) : Set (Space d) := Set.Icc 0 (fun _ => (N:ℝ))

/-- The real grand partition function at activity exp(t). -/
def realPartition (f : Space d → ℝ) (D : Set (Space d)) (t : ℝ) :=
  ∑' n, gasCoeff f D n * Real.exp t ^ n

def logPartition (f : Space d → ℝ) (D : Set (Space d)) (t : ℝ) :=
  Real.log (realPartition f D t)

def boxPressure (f : Space d → ℝ) (N : ℕ) (t : ℝ) :=
  logPartition f (cube d N) t / (N:ℝ)^d

/-- Pressure as the infimum over cubes of positive integer side length. -/
def physicalPressure (f : Space d → ℝ) (t : ℝ) :=
  sInf {v | ∃ N : ℕ, 0 < N ∧ v = boxPressure f N t}

/-- Exclusion of pairs at Euclidean distance less than one. -/
def hardCore (x : Space 3) : ℝ := if (∑ j, (x j)^2) < 1 then 1 else 0

/-- Number density at close packing of spheres of unit diameter. -/
def closeDensity := Real.sqrt 2

def supportsLine (p : ℝ → ℝ) (t ρ : ℝ) := ∀ s : ℝ, p t + (s-t)*ρ ≤ p s

def entropyDual (p : ℝ → ℝ) (ρ : ℝ) := sInf {y | ∃ t : ℝ, y = p t - ρ*t}

namespace Packing

def basal : Space 3 := ![1,0,0]
def second : Space 3 := ![1/2,Real.sqrt 3 / 2,0]
def up : Space 3 := ![0,0,Real.sqrt (2/3)]

abbrev Cell (k : ℕ) := Fin (k^2) × Fin (k^2) × Fin k
def pin {k : ℕ} (j : Cell k) := j.1.val = 0 ∧ j.2.1.val = 0 ∧ j.2.2.val = 0
abbrev Free (k : ℕ) := {i : Cell k // ¬pin i}

/-- Cumulative horizontal shift for a word of layer signs. -/
def point {k : ℕ} (w : Fin k → ℤ) (j : Cell k) : Space 3 :=
  (j.1.val : ℝ) • basal + (j.2.1.val : ℝ) • second + (j.2.2.val : ℝ) • up +
  ((∑ l : Fin k, if l < j.2.2 then (w l : ℝ) else 0)/3) • (basal + second)

def vector {k : ℕ} (w : Fin k → ℤ) (i j : Cell k) (a b c : ℤ) :=
  point w j - point w i + ((a:ℝ)*k^2) • basal + ((b:ℝ)*k^2) • second + ((c:ℝ)*k) • up

def field {k : ℕ} (Y : Free k → Space 3) (j : Cell k) :=
  if h : pin j then 0 else Y ⟨j,h⟩

/-- Linearized contact constraints on the pinned torus. -/
def poly {k : ℕ} (w : Fin k → ℤ) (u : ℝ) : Set (Free k → Space 3) :=
  {Y | ∀ i j : Cell k, ∀ a b c : ℤ, let r := vector w i j a b c
    (∑ l, (r l)^2) = 1 → 0 ≤ (if r 2 = 0 then u else 2-u) +
      ∑ l, r l * (field Y j l - field Y i l)}

def gain (k : ℕ) :=
  Real.log (sSup {v : ℝ | ∃ w : Fin k → ℤ, (∀ i, |w i| = 1) ∧ 3 ∣ ∑ i, w i ∧
    ∃ u ∈ Set.Icc (0:ℝ) 2, v = volume.real (poly w u)}) / (k:ℝ)^5

def scale (t : ℝ) := ⌊t ^ (1/10:ℝ)⌋₊
def slopeError (t : ℝ) := Real.log t / t ^ (1/20:ℝ)
def excess (t : ℝ) := physicalPressure hardCore t / closeDensity - t + 3*Real.log t + 3

end Packing

namespace Counts

/-- A grand partition function from the fixed-count configuration integrals. -/
def grand (Q : ℕ → ℝ) (t : ℝ) := ∑' n, Q n * Real.exp t ^ n

/-- Deficit on the scale of the typical shortfall at large log activity.
The normalization a is the product of close-packing density and volume. -/
def shortfall (a t : ℝ) (n : ℕ) := t * (1 - n / a)

/-- Probability under the grand canonical law that the shortfall belongs to A. -/
def event (Q : ℕ → ℝ) (a t : ℝ) (A : Set ℝ) :=
  (∑' n : ℕ, if shortfall a t n ∈ A then Q n * Real.exp t ^ n else 0) / grand Q t

/-- Finite part of the rate function, used only at positive arguments. -/
def cost (y : ℝ) := y - 3 - 3 * Real.log (y / 3)

/-- Large deviations at speed a with infinite cost on the nonpositive half-line.
The upper bound takes every real exponent strictly below the closed-set infimum.
The lower bound tests exponents strictly above the cost of each positive point. -/
def largeDeviations (Q : ℕ → ℕ → ℝ) (a t : ℕ → ℝ) : Prop :=
  (∀ F : Set ℝ, IsClosed F → ∀ b : ℝ, (∀ y ∈ F, 0 < y → b < cost y) →
    ∀ᶠ j in atTop, event (Q j) (a j) (t j) F ≤ Real.exp (-(a j) * b)) ∧
  (∀ G : Set ℝ, IsOpen G → ∀ y ∈ G, 0 < y → ∀ b : ℝ, cost y < b →
    ∀ᶠ j in atTop, Real.exp (-(a j) * b) ≤ event (Q j) (a j) (t j) G)

def freeCube (L : ℝ) : Set (Space 3) := Set.Icc 0 (fun _ => L)
def speed (L : ℝ) := closeDensity * L^3

end Counts

/-- The radius ratio evaluated at a prescribed rod pressure parameter. -/
def responseFactor (τ w : ℝ) := w * Real.exp (1-w-2*τ*w/(1-w))

/-- Optimal radius comparison for a given relative increase of mass. -/
def responseProfile (τ : ℝ) := sSup (responseFactor τ '' Set.Ioo (0:ℝ) 1)

/-- Iterated forward difference of a sequence. -/
def difference : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, p, i => p i
  | l+1, p, i => difference l p (i+1) - difference l p i

/-- A hard core together with a separated forbidden interval of distances. -/
def shell (b : ℝ) (x : Space 1) : ℝ :=
  if |x 0| < 3 ∨ b ≤ |x 0| ∧ |x 0| < 6 then 1 else 0

/-- Signed rooted coefficients without a change of length scale. -/
def moment {d : ℕ} (f : Space d → ℝ) (n : ℕ) :=
  (-1:ℝ)^n * (n+1:ℝ) * graphMayer f (n+1)

/-- The matrix on monomials of degree less than n, evaluated on a square. -/
def hankel (u : ℕ → ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * u (i.val + j.val)

/-- Hard core of length one, with weight p up to the outer edge of the barrier. -/
def barrier (h p : ℝ) (x : Space 1) : ℝ :=
  if |x 0| < 1 then 1 else if |x 0| < 1+h then 1-p else 0

/-- The number of zeros on a set is bounded below using entire divisibility. -/
def zerosAtLeast (Z : ℂ → ℂ) (K : Set ℂ) (u : ℝ) : Prop :=
  ∃ k : ℕ, u ≤ k ∧ ∃ ζ : Fin k → ℂ, (∀ i, ζ i ∈ K) ∧
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, Z z = G z * ∏ i, (z - ζ i)

/-- The complement of the radial distribution function at a pair displacement. -/
def thresholdGas (τ : Measure ℝ) (x : Space 1) := 1 - τ.real (Set.Iic |x 0|)

/-- A positive core radius a, with threshold distances at most twice the core. -/
structure Thresholds (a : ℝ) (τ : Measure ℝ) : Prop where
  pos : 0 < a
  law : IsProbabilityMeasure τ
  bounds : ∀ᵐ t ∂τ, t ∈ Set.Icc a (2*a)
  support : ∀ b : ℝ, a < b → 0 < τ (Set.Iio b)

/-- Column zero of the n-th power of a tridiagonal matrix. -/
def firstColumn (J : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n+1, j => ∑ k ∈ Finset.range (j+2), J j k * firstColumn J n k

/-- The operator bound is tested on finite principal blocks. -/
structure JacobiModel (M : ℕ → ℝ) (B : ℝ) (J : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  band : ∀ i j, i+1 < j → J i j = 0
  bound : ∀ n (c : Fin n → ℝ),
    ∑ i : Fin n, (∑ j : Fin n, J i j * c j)^2 ≤ B^2 * ∑ i : Fin n, c i ^ 2
  powers : ∀ n, firstColumn J n 0 = M n

/-- Total interaction between points of two regions. -/
def crossing {d : ℕ} (f : Space d → ℝ) (A E : Set (Space d)) : ℝ :=
  ∫ x in A, ∫ y in E, f (x-y)

/-- Translation criterion for finite positive volume regions. -/
def folner {d : ℕ} (A : ℕ → Set (Space d)) :=
  ∀ u : Space d, Tendsto (fun n =>
    volume.real {x | x ∈ A n ∧ x+u ∉ A n} / volume.real (A n)) atTop (𝓝 0)

/-- Centres in A whose closed sup norm ball of radius L misses less than h units of volume. -/
def centres {d : ℕ} (A : Set (Space d)) (L h : ℝ) :=
  {x ∈ A | volume.real (Metric.closedBall x L \ A) < h}

end
end MayerRatios
-- END SHARED DEFINITIONS

open MayerRatios

namespace MayerRatiosChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

variable {d : ℕ} {ι : Type}

/-- Version of the uniform ratio theorem for the signed connected graph integral. -/
theorem graphRatio : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (graphMayer f (n+2) / graphMayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by sorry

/-- The activity radius and the limit of the consecutive coefficient ratio. -/
theorem activityLaw {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧
    Tendsto (fun n => mayer f (n+2) / mayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (mayer f n : ℂ) * z^n)) := by sorry

/-- The signed connected graph definition equals the rooted tree definition at every order. -/
theorem graphMayer_eq_mayer {f : Space d → ℝ} (hf : Repulsive f) :
    graphMayer f = mayer f := by sorry

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by sorry

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by sorry

/-- Universal growth bounds and finite-order estimates. -/
theorem growthBounds {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.sqrt (9/8) ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (∀ n : ℕ, 1 ≤ rooted f n ∧ rooted f n ≤ growth f ^ n) ∧
    (∀ K : ℕ, 0 < K → ∃ j : ℕ, K < 3*j ∧ j ≤ K ∧
      Real.log (growth f) ≤ Real.log (rooted f j) / j + allowance K) ∧
    ∀ n : ℕ, 1 ≤ n → n * Real.log (growth f) - Real.log (rooted f n) ≤
      (1 + Real.log n / Real.log (3/2)) * (6 * Real.log (n+1:ℝ) + 5) := by sorry

/-- The exact range is realized in dimension one. -/
theorem growthRange : {a : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ a = growth f} =
      Set.Ico (Real.exp 1 / 2) (Real.exp 1) := by sorry

/-- Equivalent equality cases in the coefficient, growth and critical pressure bounds. -/
theorem rodEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let eq := d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0
    (rooted f 2 = 9/8 ↔ eq) ∧ (growth f = Real.exp 1 / 2 ↔ eq) ∧
    (edgePressure (rooted f) (growth f)⁻¹ = 2 ↔ eq) := by sorry

/-- Equality at a single rooted coefficient characterizes rods. -/
theorem coefficientEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {n : ℕ} (hn : 2 ≤ n) :
    rooted f n = (n+1:ℝ)^n / (2^n * n.factorial) ↔
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0 := by sorry

/-- Higher differences on the exponential growth scale, uniformly over all interactions. -/
theorem differenceBounds (l : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      let v := fun i => (growth f)⁻¹ ^ i * rooted f i
      |difference l v n| ≤ K * v n * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ))^l := by sorry

/-- Holomorphic continuation of the pressure on the angular domain in physical units. -/
theorem pressureContinuation {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ P : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < radius f → HasSum (fun n => (mayer f n : ℂ) * z^n) (P z)) ∧
      ∀ z : ℂ, ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35) → DifferentiableAt ℂ P z := by sorry

/-- No analytic germ at the negative endpoint can continue the pressure from the disc. -/
theorem pressureSingularity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ¬∃ P : ℂ → ℂ, AnalyticAt ℂ P (-(radius f : ℂ)) ∧
      ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) (radius f)] (-(radius f : ℂ)),
        P z = ∑' n, (mayer f n : ℂ) * z^n := by sorry

/-- Radial bound and critical tail at fixed dimension and interaction. -/
theorem dimensionEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let u := rooted f
    ∃ B : ℝ, 0 < B ∧ (∀ x : ℝ, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ B) ∧
      ∀ N : ℕ, 1 ≤ N →
        (edgePressure u r - ∑ n ∈ Finset.range N, u n * r^(n+1) / (n+1:ℝ))^(d+1) *
          (N:ℝ)^d ≤ B := by sorry

/-- Differential inequality and uniform control up to the edge. -/
theorem uniformEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (x : ℝ) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let r := (growth f)⁻¹
    let U := stepSeries (rooted f)
    Summable (fun n => rooted f n * x^n) ∧
    (∃ a : ℝ, HasDerivAt U a x ∧ (U x)^2 + x*(U x)^3/4 ≤ a) ∧
      (r-x)*(5*r-3*x)*(U x)^2 ≤ 4 := by sorry

/-- Absolute convergence of the pressure at its critical modulus, with a universal bound. -/
theorem edgeSum {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    Summable (fun n => rooted f n * r^(n+1) / (n+1:ℝ)) ∧
      edgePressure (rooted f) r ≤ 2 := by sorry

/-- Comparison with the unrooted Cayley series, followed by the radial tail. -/
theorem pressureCeiling {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    edgePressure u (Real.exp 1)⁻¹ ≤ 1/2 ∧
      edgePressure u (growth f)⁻¹ ≤ 1/2 + 2 * Real.sqrt (2 * (1 - growth f / Real.exp 1)) := by sorry

/-- The full interval of limiting absolute pressures occurs already on the line. -/
theorem edgeRange :
    {p : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ p = edgePressure (rooted f) (growth f)⁻¹} =
      Set.Ioc (1/2) 2 := by sorry

/-- Cumulative susceptibility at the edge. -/
theorem markedMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    H - (2*r*H^2 + α*r^2*H^3)/(N+1:ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (j+1:ℝ) * rooted f j * r^j := by sorry

/-- Divergence and lower growth of the susceptibility. -/
theorem markedEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    let χ := stepSeries (fun j : ℕ => (j+1:ℝ) * rooted f j)
    Tendsto χ (𝓝[<] r) atTop ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r-x)*χ x^2*(2*α*r+δ) := by sorry

/-- Finite regions have a zero-free closed disk, including the critical circle. -/
theorem volumeExp {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (z : ℂ) (hz : ‖z‖ ≤ radius f) :
    Summable (fun n => (gasCoeff f D n : ℂ) * z^n) ∧
    Summable (fun n => (clusterCoeff f D n : ℂ) * z^n) ∧
    gasSum f D z = Complex.exp (clusterSum f D z) ∧ gasSum f D z ≠ 0 ∧
    Real.exp (-(2*volume.real D / mass f)) ≤ ‖gasSum f D z‖ := by sorry

/-- The triangle and four-cycle contributions force a logarithmic gap. -/
theorem cycleGap {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let T₃ := (∫ z : Space d × Space d,
      f z.1 * f z.2 * f (z.1-z.2) ∂volume.prod volume) / mass f ^ 2
    let T₄ := energy f / mass f ^ 3
    T₃ / (2*Real.exp 1^2) + T₄ / (6*Real.exp 1^3) ≤
      Real.log (Real.exp 1 / growth f) := by sorry

/-- Loss relative to the Cayley value at each fixed order. -/
theorem cayleyLoss {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let A := (n+1:ℝ)^n / (n+1).factorial
    let T₄ := energy f / mass f ^ 3
    0 ≤ A - rooted f n ∧ A - rooted f n ≤ n^2 * Real.sqrt T₄ * A := by sorry

/-- A criterion for approach to the tree endpoint in varying dimension. -/
theorem treeEndpoint {d : ℕ → ℕ} (hd : ∀ j, 0 < d j)
    {f : (j : ℕ) → Space (d j) → ℝ} (hf : ∀ j, Repulsive (f j)) :
    let r := fun j => (growth (f j))⁻¹
    let Q := fun j => edgePressure (rooted (f j)) (r j)
    let T₄ := fun j => energy (f j) / mass (f j) ^ 3
    (Tendsto r atTop (𝓝 (Real.exp 1)⁻¹) ↔ Tendsto T₄ atTop (𝓝 0)) ∧
      (Tendsto Q atTop (𝓝 (1/2)) ↔ Tendsto T₄ atTop (𝓝 0)) := by sorry

/-- A common zero-free region for all finite activity profiles. -/
theorem fieldDomain {d : ℕ} (hd : 0 < d) {f v : Space d → ℝ} (hf : Repulsive f)
    (hv : Gate v) (hi : Integrable v) {z : ℂ}
    (hz : ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)) :
    (∑' n, (((∫ X : Fin n → Space d, (∏ i, v (X i)) * boltzmann f X) /
      n.factorial : ℝ) : ℂ) * z^n) ≠ 0 := by sorry

/-- Normalized holomorphic logarithms converge throughout the common zero-free region. -/
theorem folnerDomain {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (h : folner A) :
    let Ω := {z : ℂ | ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)}
    ∃ (P : ℂ → ℂ) (p : ℕ → ℂ → ℂ), DifferentiableOn ℂ P Ω ∧
      (∀ z : ℂ, ‖z‖ < radius f → P z = ∑' n, (graphMayer f n : ℂ) * z^n) ∧
      (∀ j, DifferentiableOn ℂ (p j) Ω ∧ p j 0 = 0 ∧ ∀ z ∈ Ω,
        gasSum f (A j) z = Complex.exp ((volume.real (A j) : ℂ) * p j z)) ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn p P atTop K := by sorry

/-- All positive activities admit a two-sided estimate in terms of boundary interaction. -/
theorem freeBoundary {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) (t : ℝ) :
    let z := Real.exp t
    let D := logPartition f A t - volume.real A * physicalPressure f t
    z^2 / 2 * Real.exp (-2*z*mass f) * crossing f A Aᶜ ≤ D ∧
      D ≤ z^2 * crossing f A Aᶜ := by sorry

/-- A single pressure value detects Følner convergence. -/
theorem boundaryCriterion {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    let p := fun n t => logPartition f (A n) t / volume.real (A n)
    let P := fun z : ℂ => ∑' n, (graphMayer f n : ℂ) * z^n
    ((∃ t : ℝ, Tendsto (fun n => p n t) atTop (𝓝 (physicalPressure f t))) ↔ folner A) ∧
    (folner A ↔ ((∀ M : ℝ, TendstoUniformlyOn p (physicalPressure f) atTop (Set.Iic M)) ∧
      TendstoUniformlyOn (fun n z => clusterSum f (A n) z / (volume.real (A n) : ℂ))
        P atTop {z : ℂ | ‖z‖ ≤ radius f})) := by sorry

/-- Enlarging the region trades volume against residual boundary interaction. -/
theorem guardPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A B : Set (Space d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hv : volume B ≠ ⊤) (hs : A ⊆ B) (t : ℝ) :
    let z := Real.exp t
    logPartition f A t + z^2/2 * Real.exp (-2*z*mass f) * crossing f B Bᶜ ≤
      volume.real B * physicalPressure f t + z^2 * crossing f A Bᶜ := by sorry

/-- A pointwise choice of costs on the exterior. -/
theorem clippedPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) (t : ℝ) :
    logPartition f A t - volume.real A * physicalPressure f t ≤
      ∫ y in Aᶜ, min (physicalPressure f t) ((Real.exp t)^2 * ∫ x in A, f (x-y)) := by sorry

/-- Approaching the negative edge is equivalent to having arbitrarily full patches. -/
theorem edgeApproach {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ z ∈ Metric.ball (-(radius f : ℂ)) ε, gasSum f (A n) z = 0) ↔
      ∀ L h : ℝ, 0 < L → 0 < h → ∀ᶠ n in atTop, (centres (A n) L h).Nonempty := by sorry

/-- Positive zero density requires a positive volume fraction at each fixed scale. -/
theorem edgeMultiplicity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      zerosAtLeast (gasSum f (A n)) (Metric.ball (-(radius f : ℂ)) ε) (c*volume.real (A n))) ↔
      ∀ L h : ℝ, 0 < L → 0 < h → ∃ b : ℝ, 0 < b ∧
        ∀ᶠ n in atTop, b * volume.real (A n) ≤ volume.real (centres (A n) L h) := by sorry

/-- Full volume fraction at every scale is the Følner condition. -/
theorem edgeFull {d : ℕ} (hd : 0 < d) {A : ℕ → Set (Space d)}
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ L h : ℝ, 0 < L → 0 < h →
      Tendsto (fun n => volume.real (centres (A n) L h) / volume.real (A n)) atTop (𝓝 1)) ↔
      folner A := by sorry

/-- The exact pressure equation for a core of length three and an excluded shell. -/
theorem shellPressure (b : ℝ) (hb : b ∈ Set.Icc (3:ℝ) 6) :
    Repulsive (shell b) ∧ ∀ t : ℝ, let P := physicalPressure (shell b) t
      P = Real.exp t * (Real.exp (-3*P) + Real.exp (-6*P) - Real.exp (-b*P)) := by sorry

/-- A translation-invariant gas with a negative Hankel direction. -/
theorem negativeSquare :
    Repulsive (shell 4) ∧ ∃ c : Fin 17 → ℝ, hankel (moment (shell 4)) 17 c < 0 := by sorry

/-- Symmetric powers cannot represent these moments, even in a real pre-Hilbert space. -/
theorem noSymmetricPowers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y)) (v : E) :
    ¬ ∀ n : ℕ, moment (shell 4) n = inner ℝ v ((T ^ n) v) := by sorry

/-- No finite initial block certifies Hankel positivity, even within this family. -/
theorem lateFailure (m : ℕ) : ∃ b ∈ Set.Icc (4:ℝ) 6, Repulsive (shell b) ∧
      (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment (shell b)) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment (shell b)) k c < 0 := by sorry

/-- Arbitrarily late failure for smooth, even, compactly supported nonnegative potentials. -/
theorem smoothFailure (m : ℕ) : ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment f) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment f) k c < 0 := by sorry

/-- No single analytic pressure on the upper and right half-planes extends the physical law. -/
theorem nonrealObstruction :
    ∀ᶠ L : ℝ in atTop,
      let b := 3 * (1 + Real.exp (-L) / L)
      Repulsive (shell b) ∧ ¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
        ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell b) t : ℂ) := by sorry

/-- Deleting any finite prefix still leaves a negative square for narrow gaps. -/
theorem everyShiftFails :
    ∀ᶠ b : ℝ in 𝓝[>] 3, Repulsive (shell b) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment (shell b) (n+j)) k c < 0 := by sorry

/-- Every fixed test with a fixed shift passes in a sufficiently small right neighbourhood. -/
theorem fixedShiftPasses (j m : ℕ) : ∀ᶠ b : ℝ in 𝓝[>] 3, ∀ c : Fin m → ℝ, c ≠ 0 →
      0 < hankel (fun n => moment (shell b) (n+j)) m c := by sorry

/-- One activity for any probe gas certifies a positive density of nonreal zeros. -/
theorem nonrealZeros {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {m : ℕ} (c : Fin m → ℝ) (h : hankel (fun n => moment f (n+1)) m c < 0) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ g : Space d → ℝ, Repulsive g → ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
          logPartition g A t / volume.real A < physicalPressure g t + δ →
          zerosAtLeast (gasSum f A) K (a * volume.real A) := by sorry

/-- A shifted obstruction for a gap of width one. -/
theorem shiftedFailure :
    ∃ c : Fin 21 → ℝ, hankel (fun n => moment (shell 4) (n+1)) 21 c < 0 := by sorry

/-- Smooth finite potentials can have a shifted negative square. -/
theorem smoothShifted : ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ ∃ c : Fin 21 → ℝ, hankel (fun n => moment f (n+1)) 21 c < 0 := by sorry

/-- Theorem `th:robust`. No holomorphic upper continuation of the pressure germ exists and every shifted Hankel test eventually fails near each narrow gap. -/
theorem softObstruction :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space 1 → ℝ, Repulsive f →
      (∀ x : Space 1, 6 ≤ |x 0| → f x = 0) →
      (∫ t : ℝ in Set.Icc 0 6, |f (fun _ => t) - shell b (fun _ => t)|) < δ →
      (¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ ‖z‖ < r} ∧
        ∀ᶠ x : ℝ in 𝓝[>] 0, F x = (physicalPressure f (Real.log x) : ℂ)) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by sorry

/-- An inverse from the physical pressure to a nonreal square-root branch point. -/
theorem squareBranch :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space 1 → ℝ, Repulsive f →
      (∀ x : Space 1, 6 ≤ |x 0| → f x = 0) →
      (∫ t : ℝ in Set.Icc 0 6, |f (fun _ => t) - shell b (fun _ => t)|) < δ →
      ∃ (R x : ℝ) (A : ℂ → ℂ) (V : Set ℂ) (a : ℂ),
        x ∈ Set.Ioo 0 R ∧ (A x).re ∈ Set.Ioo 0 R ∧
        AnalyticOnNhd ℂ A (Complex.ofReal '' Set.Icc 0 R) ∧
        (∀ t ∈ Set.Icc (0:ℝ) R, (A t).im = 0 ∧ 0 < (deriv A t).re) ∧
        (∀ z ∈ Set.Ioo (0:ℝ) R, physicalPressure f (Real.log z) ∈ Set.Ioo 0 R ∧
          A (physicalPressure f (Real.log z)) = z) ∧
        IsOpen V ∧ IsPathConnected V ∧ AnalyticOnNhd ℂ A V ∧
        (∀ s ∈ V, 0 < (A s).im ∧ deriv A s ≠ 0) ∧
        (∀ᶠ y : ℝ in 𝓝[>] 0, (x:ℂ) + y * Complex.I ∈ V) ∧ (∀ᶠ s in 𝓝[≠] a, s ∈ V) ∧
        AnalyticAt ℂ A a ∧ 0 < (A a).im ∧
        ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a = 0 ∧ deriv u a ≠ 0 ∧
          ∀ᶠ s in 𝓝 a, A s = A a + u s ^ 2 := by sorry

/-- A smooth potential can pass a prescribed finite family of tests while having a negative square for every shift. -/
theorem smoothTails (J m : ℕ) :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧
      (∀ j ≤ J, ∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (fun n => moment f (n+j)) m c) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by sorry

/-- The moment integral on a strictly decreasing curve for monotone gap weights. -/
theorem monotoneMoments {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    Repulsive (thresholdGas τ) ∧
    ∃ D : ℝ → ℝ, ContinuousOn D (Set.Icc 0 (Real.pi / a)) ∧
      StrictAntiOn D (Set.Icc 0 (Real.pi / a)) ∧
      D 0 = (radius (thresholdGas τ))⁻¹ ∧ D (Real.pi / a) = 0 ∧
      ∀ n : ℕ, moment (thresholdGas τ) n =
        (∫ y in Set.Icc 0 (Real.pi / a), D y ^ (n+1)) / Real.pi := by sorry

/-- All the Hankel tests are strictly positive for nonzero polynomials. -/
theorem monotoneHankel {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ)
    (m : ℕ) (c : Fin m → ℝ) (hc : c ≠ 0) :
    0 < hankel (moment (thresholdGas τ)) m c := by sorry

/-- Analytic continuation of the pressure to the plane cut at the negative activity edge. -/
theorem monotonePressure {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ P : ℂ → ℂ,
      AnalyticOnNhd ℂ P {z | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re} ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ < radius (thresholdGas τ) →
        HasSum (fun n => (graphMayer (thresholdGas τ) n : ℂ)*z^n) (P z) := by sorry

/-- Orthonormal polynomials give a bounded symmetric tridiagonal representation. -/
theorem monotoneJacobi {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ J, JacobiModel (moment (thresholdGas τ)) (radius (thresholdGas τ))⁻¹ J := by sorry

/-- Positive linear density of partition zeros in any prescribed narrow sector. -/
theorem highBarrier {h ε : ℝ} (hh : 0 < h) (hw : h ≤ 1) (he : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), Repulsive (barrier h p) ∧
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
        zerosAtLeast (gasSum (barrier h p) (Set.Icc 0 (fun _ => L))) K (c*L) := by sorry

/-- Low square barriers have no limiting zeros in the slit plane. -/
theorem lowBarrier {h : ℝ} (hh : 0 < h) (hw : h ≤ 1) :
    ∀ᶠ p : ℝ in 𝓝[≤] (1:ℝ), Repulsive (barrier h p) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z.im ≠ 0 ∨ -radius (barrier h p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ K, gasSum (barrier h p) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by sorry

/-- Testing only negative activities determines the largest possible excess growth. -/
theorem cutTest {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    let B : ℂ → ℂ := fun s => ∫ t : ℝ, Complex.exp ((t:ℂ)*(-s)) ∂τ
    let ahead := fun d : ℝ => ∃ x : ℝ, x < 0 ∧ ∃ s t : ℂ,
      0 < s.im ∧ s.im < Real.pi ∧ s = x * B s ∧ t = x * B t ∧ s.re + d < t.re
    let D := {z : ℂ | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re}
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P D ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      (∀ d : ℝ, 0 ≤ d → ((∃ z : ℂ, 0 < z.im ∧ ∃ t : ℂ, t = z * B t ∧
        (P z).re + d < t.re) ↔ ahead d)) ∧
      (¬ ahead 0 → (∀ z ∈ D, P z = z * B (P z) ∧
        deriv (fun s => s - z * B s) (P z) ≠ 0 ∧
        ∀ t : ℂ, t = z * B t → t ≠ P z → t.re < (P z).re) ∧
        ∀ A : Set ℂ, IsCompact A → A ⊆ D → ∀ᶠ L : ℝ in atTop,
          ∀ z ∈ A, gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (ahead 0 → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) A (η*L)) := by sorry

/-- At full width there is a sharp transition in the limiting location of partition zeros. -/
theorem barrierTransition :
    let K := sInf {r : ℝ | ∃ y b : ℝ, 0 < y ∧ y < Real.pi ∧
      (0 < -Real.cos y ∧ 0 < b ∧ ∃ v : ℝ, Real.pi < v ∧ 1+2*b*Real.cos v = 0 ∧
        Real.sinc y*v = 2*b*(-Real.cos y)*Real.sin v) ∧
      r = b*Real.exp ((-Real.cos y+b)/Real.sinc y)/(1+2*b*(-Real.cos y))}
    0 < K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ((1-p)/p ≤ K → ∀ A : Set ℂ, IsCompact A →
        (∀ z ∈ A, z.im ≠ 0 ∨ -radius (barrier 1 p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ A, gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (K < (1-p)/p → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L))) A (η*L)) := by sorry

/-- Tilted second moments give a sector without accumulation of zeros. -/
theorem sectorFree {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hv : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ∃ b : ℝ,
      (1+x^2) * (∫ t, (t-b)^2 * Real.exp (-x*t) ∂τ) ≤ C * ∫ t, Real.exp (-x*t) ∂τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, |z.im| < η*z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by sorry

/-- A positive atom at the core suffices for a sector. -/
theorem atomSector {τ : Measure ℝ} (ht : Thresholds 1 τ) (hm : 0 < τ {1}) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, |z.im| < η*z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by sorry

/-- In the weak topology a generic fixed law has zeros in every positive sector. -/
theorem genericSectors : ∀ᶠ μ : ProbabilityMeasure (Set.Icc (1:ℝ) 2) in residual _,
      let τ := Measure.map (fun x => x.val) (μ : Measure (Set.Icc (1:ℝ) 2))
      Thresholds 1 τ ∧ ∀ ε M : ℝ, 0 < ε → 0 < M →
        ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
            zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) K (c*L) := by sorry

open scoped ContDiff

/-- A fixed smooth monotone Mayer function with zeros in every positive sector. -/
theorem smoothSectors : ∃ f : Space 1 → ℝ, Repulsive f ∧ ContDiff ℝ ∞ f ∧
      (∀ x, |x 0| ≤ 1 → f x = 1) ∧ (∀ x, 2 ≤ |x 0| → f x = 0) ∧
      StrictAntiOn (fun r : ℝ => f (fun _ => r)) (Set.Icc 1 2) ∧
      ∀ ε M : ℝ, 0 < ε → 0 < M →
        ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
            zerosAtLeast (gasSum f (Set.Icc 0 (fun _ => L))) K (c*L) := by sorry

/-- Universal real-rootedness is equivalent to log concavity of the gap probabilities. -/
theorem realZeros {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (μ : Measure (Space 1)) [IsFiniteMeasure μ] (z : ℂ),
      (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
        ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 →
      z.im = 0 ∧ z.re < 0 := by sorry

/-- Uniform activity on unions of at most six intervals tests convexity of the gap cost. -/
theorem intervals {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (A : List (ℝ × ℝ)), A.length ≤ 6 → ∀ z : ℂ,
      gasSum (thresholdGas τ) {x | ∃ p ∈ A, x 0 ∈ Set.Ico p.1 p.2} z = 0 →
      z.im = 0 ∧ z.re < 0 := by sorry

/-- Log concavity of cell masses excludes limiting zeros away from the cut. -/
theorem concaveZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : ∀ u v h : ℝ, u+h ≤ v → 0 < h →
      τ.real (Set.Ico u (u+h)) * τ.real (Set.Ico (v+h) (v+2*h)) ≤
      τ.real (Set.Ico (u+h) (u+2*h)) * τ.real (Set.Ico v (v+h))) :
    ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by sorry

/-- Bond differentiation with a uniform bound for the error in the convolution. -/
theorem bondVariation {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {ε : ℝ} (hε : ∀ x, g x - f x ≤ ε) (n : ℕ) :
    ContinuousOn (fun t => raw (blend f g t) (n+1)) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ a : ℝ,
      HasDerivAt (fun s => raw (blend f g s) (n+1)) a t ∧ 0 ≤ a ∧
      let u := raw (blend f g t)
      let B := (mass g - mass f) * (n+2:ℝ) / 2 * convolution u u n
      a ≤ B ∧ B - a ≤ ε * (n+1:ℝ)*(n+2:ℝ)/2 * u (n+1) := by sorry

/-- The characteristic map has an interior maximum at positive added mass. -/
theorem criticalPoint {d : ℕ} (hd : 0 < d) {f : Space d → ℝ}
    (hf : Repulsive f) {H : ℝ} (hH : 0 < H) :
    ∃ y ∈ Set.Ioo 0 (radius f), shiftedPoint f H y = limitingRadius f H ∧
      HasDerivAt (shiftedPoint f H) 0 y ∧ StrictMonoOn (shiftedPoint f H) (Set.Icc 0 y) := by sorry

/-- Diffuse additions attain the lower bound in the limit. -/
theorem diffuseLimit {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, g j x - f x ≤ ε) :
    Tendsto (fun j => radius (g j)) atTop (𝓝 (limitingRadius f H)) := by sorry

/-- The infimum ranges over all repulsions above f with fixed extra mass. -/
theorem infimumRadius {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    IsGLB {R | ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧ R = radius g}
      (limitingRadius f H) := by sorry

/-- Uniform modulus of the logarithmic activity radius on a fixed mass class. -/
theorem holderRadius {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hm : mass g = mass f)
    {q : ℝ} (hq : 0 ≤ q) (h : (∫ x, |g x - f x|) ≤ q^3 * mass f) :
    |Real.log (radius g) - Real.log (radius f)| ≤ (3/2:ℝ)*q^2 := by sorry

/-- The unique maximizer is characterized by the stationarity equation. -/
theorem maximumProfile {τ : ℝ} (ht : 0 < τ) : ∃ w ∈ Set.Ioo (0:ℝ) 1, (1-w)^3 = 2*τ*w ∧
      responseFactor τ w = responseProfile τ ∧
      ∀ v ∈ Set.Ioo (0:ℝ) 1, v ≠ w → responseFactor τ v < responseFactor τ w := by sorry

/-- Leading loss of radius as the relative change tends to zero from the right. -/
theorem profileLimit :
    Tendsto (fun q : ℝ => (1-responseProfile (q^3/2))/q^2) (𝓝[>] 0) (𝓝 (3/2)) := by sorry

/-- Rods are exactly the interactions for which the uniform comparison is optimal. -/
theorem optimalProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    radius f * responseProfile (H/mass f) ≤ limitingRadius f H ∧
    (radius f * responseProfile (H/mass f) = limitingRadius f H ↔
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0) := by sorry

/-- Any individual increase of positive mass gives strict comparison, even for signed changes. -/
theorem strictChange {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hH : 0 < ∫ x, max (g x - f x) 0) :
    limitingRadius f (∫ x, max (g x - f x) 0) < radius g := by sorry

/-- Loss in the radius estimate from the closed path with four edges. -/
theorem energyGap {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {H : ℝ} (hH : 0 < H) (hm : mass g - mass f = H)
    {T : ℝ} (hT : T ∈ Set.Ioo (0:ℝ) 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 (radius f))
    (he : shiftedPoint f H y = limitingRadius f H) :
    let z := shiftedPoint f (T*H) y
    (1-T) * H * T^4 * z^4 * energy (g-f) / 4 ≤
      Real.log (radius g / limitingRadius f H) := by sorry

/-- No positive addition of a fixed mass attains the infimal radius. -/
theorem unattained {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {H : ℝ} (hH : 0 < H) (hm : mass g - mass f = H) :
    limitingRadius f H < radius g := by sorry

/-- The radius converges to its infimum precisely for additions of vanishing additive energy. -/
theorem energyCriterion {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H) :
    Tendsto (fun j => radius (g j)) atTop (𝓝 (limitingRadius f H)) ↔
      Tendsto (fun j => energy (g j - f)) atTop (𝓝 0) := by sorry

/-- Sharp fixed-mass modulus for pure exclusions. -/
theorem sharpExclusions {a b : ℝ} (ha : a < 3/2) (hb : 0 < b) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, g x = 0 ∨ g x = 1) ∧
      ∃ q ∈ Set.Ioo (0:ℝ) b, (∫ x, |g x - f x|) ≤ q^3 ∧
        a*q^2 < Real.log (radius f) - Real.log (radius g) := by sorry

/-- The hard-sphere interaction satisfies the assumptions. -/
theorem sphereRepulsive : Repulsive hardCore := by sorry

open Packing

/-- The thermodynamic conclusion from the packing and contact volume inequalities. -/
theorem highPressure {C : ℝ} (hC : 0 < C) {K : ℕ}
    (packing : ∀ k ≥ K, ∀ t : ℝ, (k:ℝ)^10 ≤ t → gain k - C*Real.log k/k ≤ excess t)
    (covering : ∀ᶠ t in atTop, excess t ≤ gain (scale t) + C * (Real.log t)^2 / scale t)
    (comparison : ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      gain j ≤ gain k + C*Real.log k/k + δ) :
    ∃ γ : ℝ, Tendsto gain atTop (𝓝 γ) ∧ Tendsto excess atTop (𝓝 γ) ∧
      (∀ᶠ k in atTop, |gain k - γ| ≤ C*Real.log k/k) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2 := by sorry

/-- A uniform estimate over all supporting slopes, including corners. -/
theorem densityRate {A γ : ℝ} (hA : 0 < A)
    (hp : ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
      |t * (1 - ρ / closeDensity) - 3| ≤ B * slopeError t := by sorry

/-- The dual entropy with the same error order as the pressure. -/
theorem entropyRate {A γ : ℝ} (hA : 0 < A)
    (hp : ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝[<] (1:ℝ),
      BddBelow {y | ∃ t : ℝ, y = physicalPressure hardCore t - (x*closeDensity)*t} ∧
      |entropyDual (physicalPressure hardCore) (x*closeDensity) / closeDensity -
        (3 * Real.log (1-x) + γ - 3*Real.log 3)| ≤ B * slopeError (3/(1-x)) ^ 2 := by sorry

/-- Deletion turns an interval large deviation principle into an exact count limit. -/
theorem exactCounts {Q : ℕ → ℕ → ℝ} (hq : ∀ j n, 0 ≤ Q j n) (hzero : ∀ j, 0 < Q j 0)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    {B : ℝ} (hb : 0 < B) (hd : ∀ᶠ j in atTop, ∀ n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ B*a j*Q j n)
    (h : Counts.largeDeviations Q a t) {N : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (hn : Tendsto (fun j => Counts.shortfall (a j) (t j) (N j)) atTop (𝓝 y)) :
    (∀ᶠ j in atTop, 0 < Q j (N j)) ∧
    Tendsto (fun j => Real.log (Q j (N j) * Real.exp (t j) ^ (N j) /
      Counts.grand (Q j) (t j)) / a j) atTop (𝓝 (-Counts.cost y)) := by sorry

/-- Deletion and comparison for arbitrary walls acting on entire configurations. -/
theorem wallWeights {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A D : Set (Space d)} (ha : MeasurableSet A) (hd : MeasurableSet D) (hv : volume D ≠ ⊤)
    (hs : A ⊆ D) {W : (n : ℕ) → (Fin n → Space d) → ℝ} (hm : ∀ n, Measurable (W n))
    (hw : ∀ n X, inside A X * boltzmann f X ≤ W n X ∧ W n X ≤ inside D X * boltzmann f X)
    (hr : ∀ n x X, W (n+1) (Fin.cons x X) ≤ W n X) :
    let Q := fun n => (∫ X, W n X) / n.factorial
    (∀ n, gasCoeff f A n ≤ Q n ∧ Q n ≤ gasCoeff f D n) ∧
      ∀ n : ℕ, (n+1:ℝ)*Q (n+1) ≤ volume.real D * Q n := by sorry

/-- Count law and entropy between free inner and outer hard-sphere regions. -/
theorem enclosedCounts {γ : ℝ} (hp : Tendsto Packing.excess atTop (𝓝 γ))
    {A D B : ℕ → Set (Space 3)} (ha : ∀ j, MeasurableSet (A j))
    (hd : ∀ j, MeasurableSet (D j)) (hb : ∀ j, MeasurableSet (B j)) (hv : ∀ j, volume (B j) ≠ ⊤)
    (hs : ∀ j, A j ⊆ D j ∧ D j ⊆ B j) (hn : ∀ j, ∀ x ∈ D j, ∀ y ∉ B j, hardCore (x-y) = 0)
    {Q : ℕ → ℕ → ℝ} (hQ : ∀ j n, gasCoeff hardCore (A j) n ≤ Q j n ∧
      Q j n ≤ gasCoeff hardCore (D j) n)
    (hdel : ∀ j n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ volume.real (D j) * Q j n)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hV : Tendsto (fun j => volume.real (D j)) atTop atTop)
    (hw : Tendsto (fun j => t j * (volume.real (B j)-volume.real (A j)) /
      volume.real (D j)) atTop (𝓝 0)) :
    let a := fun j => closeDensity * volume.real (D j)
    Counts.largeDeviations Q a t ∧ ∀ (N : ℕ → ℕ) (y : ℝ), 0 < y →
      Tendsto (fun j => Counts.shortfall (a j) (t j) (N j)) atTop (𝓝 y) →
      (∀ᶠ j in atTop, 0 < Q j (N j)) ∧
      Tendsto (fun j => Real.log (Q j (N j) * Real.exp (t j) ^ (N j) /
        Counts.grand (Q j) (t j)) / a j) atTop (𝓝 (-Counts.cost y)) ∧
      Tendsto (fun j => Real.log (Q j (N j)) / N j - 3 * Real.log (a j / N j - 1))
        atTop (𝓝 (γ - 3*Real.log 3)) := by sorry

/-- Criterion for large deviations of the deficit in free cubes. -/
theorem sphereThreshold {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Counts.largeDeviations (fun j => gasCoeff hardCore (Counts.freeCube (L j)))
        (fun j => Counts.speed (L j)) t ↔
      Tendsto (fun j => t j / L j) atTop (𝓝 0) := by sorry

end MayerRatiosChallenge
