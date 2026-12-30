module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic

@[expose] public section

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

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The coefficient of degree n in the product of a monomial with a binomial. -/
def weight (t : ℝ) (k m n : ℕ) : ℝ :=
  if k ≤ n then (m.choose (n - k) : ℝ) * t ^ (n - k) else 0

/-- Component of the mixture at its positive radius.
The pair indexes the size after deletion and the number of free sites. -/
def term (t : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  a i * weight t i.1 i.2 n

/-- Mass at a fixed degree from components with fewer than c n choices. -/
def rare (t c : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' i : ℕ × ℕ, if (i.2 : ℝ) < c * n then term t a n i else 0

/-- The normalized derivative coefficient at the negative activity edge. -/
def normalized (R : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * ((n : ℝ) + 1) * R ^ n * b (n + 1)

/-- The normalized loss per vertex. -/
def rate (v : ℕ → ℝ) (n : ℕ) : ℝ := -Real.log (v n) / n

/-- Balanced branch sizes in a rooted tree with n edges. -/
def splitSizes (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) (2 * n / 3)

/-- Upper and lower estimates used on the horizontal and sloping mean offsets. -/
def meanOffset (basal ψ : ℝ) : ℝ := (basal + ψ) / 2

/-- Virial coefficient in the packing-fraction convention at close packing. -/
def scaled (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  B (j + 1) * (Real.pi / (3 * Real.sqrt 2)) ^ j

/-- Logarithmic virial correction at index j = i+1, in packing-fraction units. -/
def correction (B : ℕ → ℝ) (i : ℕ) : ℝ :=
  (scaled B (i + 1) - 3) / ((i : ℝ) + 1)

/-- Term of the pressure integral at density fraction (36/37)³. -/
def probe (B : ℕ → ℝ) (i : ℕ) : ℝ :=
  scaled B (i + 1) * ((36 / 37 : ℝ) ^ 3) ^ (i + 1) / ((i : ℝ) + 1)

/-- Coefficients after multiplying an ordinary series by the variable. -/
def forward (f : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else f (n - 1)

/-- Partial sum through index n. -/
def sectionSum (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * x ^ i

open Finset MeasureTheory

variable {d : ℕ} {ι : Type}

/-- Independent uniform priorities of the nonroot labels. -/
def priorities (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0:ℝ) 1)

namespace Tree

/-- Displacements from the assigned parents of a pinned configuration. -/
def increments (t : Tree ι) (x : ι → Space d) (i : ι) : Space d :=
  x i - pinned x (t.parent i)

/-- Each nonroot is joined to its parent. -/
def mandatory [Fintype ι] (t : Tree ι) : Finset (Sym2 (Option ι)) :=
  univ.image fun i => Sym2.mk (some i) (t.parent i)

/-- Orient equal-level pairs by increasing priority and adjacent-level pairs
toward the preceding level. Only a potential parent outranking the actual
parent can give an optional adjacent-level edge. -/
def optional [Fintype ι] (t : Tree ι) (p : ι → ℝ) : Finset (Sym2 (Option ι)) :=
  ((univ : Finset (ι × ι)).filter (fun ij =>
    (t.depth ij.1 = t.depth ij.2 ∧ p ij.1 < p ij.2) ∨
    (t.depth ij.1 = t.depth ij.2 + 1 ∧ (t.parent ij.1).elim 0 p < p ij.2))).image
      fun ij => Sym2.mk (some ij.1) (some ij.2)

def inInterval [Fintype ι] (t : Tree ι) (p : ι → ℝ) (G : SimpleGraph (Option ι)) : Prop :=
  t.mandatory ⊆ G.edgeFinset ∧ G.edgeFinset ⊆ t.mandatory ∪ t.optional p

/-- Tree integrand in absolute positions and priorities. -/
def positioned [Fintype ι] (t : Tree ι) (f : Space d → ℝ)
    (z : (ι → Space d) × (ι → ℝ)) : ℝ :=
  (∏ i, f (t.increments z.1 i)) * t.weight f (fun i => (t.increments z.1 i, z.2 i))

end Tree

def gateHalf {d : ℕ} (i : Fin d) (x : Space d) : ℝ := if 0 < x i then 1 else 0

namespace Tree

variable {ι : Type} {d : ℕ}

/-- Only the children of the root see the additional weight. -/
def tested [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  t.weight f z * ∏ j, if t.parent j = none then g (z j).1 else 1

def testedMass [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) :=
  ∫ z, t.tested f g z ∂sample ι f

end Tree

/-- Rooted activity coefficients with the root bonds multiplied by g. -/
def gated {d : ℕ} (f g : Space d → ℝ) (n : ℕ) : ℝ :=
  (∑' t : Tree (Fin n), t.testedMass f g) / n.factorial

def halfSeries {d : ℕ} (f : Space d → ℝ) (i : Fin d) := gated f (gateHalf i)

/-- Coefficients of V' = L V. -/
def LogRates (V L : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (n+1:ℝ)*V (n+1) = convolution L V n

/-- Coefficients of V = 1 + x A U. -/
def Renews (V A U : ℕ → ℝ) : Prop := V 0 = 1 ∧ ∀ n, V (n+1) = convolution A U n

end
end MayerRatios
