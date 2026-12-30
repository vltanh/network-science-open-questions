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

/-- The per-edge allowance for descending to the next smaller scale. -/
def allowance (n : ℕ) : ℝ :=
  (6 * Real.log (n + 1 : ℝ) + 5) / n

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

/-- Cauchy product of ordinary coefficient sequences. -/
def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Coefficients after multiplying an ordinary series by the variable. -/
def forward (f : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else f (n - 1)

/-- Partial sum through index n. -/
def sectionSum (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * x ^ i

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


/-- A weight on possible bonds to a distinguished test particle. -/
structure Gate {d : ℕ} (g : Space d → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le_one : ∀ x, g x ≤ 1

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

/-- Coefficients of V' = L V. -/
def LogRates (V L : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (n+1:ℝ)*V (n+1) = convolution L V n

/-- Coefficients of V = 1 + x A U. -/
def Renews (V A U : ℕ → ℝ) : Prop := V 0 = 1 ∧ ∀ n, V (n+1) = convolution A U n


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

def speed (L : ℕ) := closeDensity * (L:ℝ)^3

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


end
end MayerRatios
-- END SHARED DEFINITIONS

open MayerRatios

namespace MayerRatiosChallenge

open Filter Topology
open scoped BigOperators Classical

open Finset MeasureTheory

variable {d : ℕ} {ι : Type}

/-- The signed pair factor has the stated value under either orientation. -/
theorem bondFactor_mk {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    (x : ι → Space d) (u v : Option ι) :
    bondFactor f x (Sym2.mk u v) = -f (pinned x u - pinned x v) := by sorry

/-- Connected graphs partition into breadth-first intervals at distinct priorities. -/
theorem penrosePartition [Fintype ι] {p : ι → ℝ} (hp : Function.Injective p)
    (G : SimpleGraph (Option ι)) :
    (G.Connected ↔ ∃! t : MayerRatios.Tree ι, t.inInterval p G) ∧
    (∀ t : MayerRatios.Tree ι, t.inInterval p G →
      G.Connected ∧ ∀ i, t.depth i = G.dist none (some i)) := by sorry

/-- Summing signed graph weights inside a fixed interval. -/
theorem penroseInterval [Fintype ι] {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    {p : ι → ℝ} (hp : Function.Injective p) (x : ι → Space d) (t : MayerRatios.Tree ι) :
    (∑ G ∈ (connectedGraphs ι).filter (t.inInterval p), graphKernel f G x) =
      (-1 : ℝ) ^ Fintype.card ι * t.positioned f (x,p) := by sorry

/-- The fixed-position connected sum for any strict priority order. -/
theorem penroseIdentity [Fintype ι] {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    {p : ι → ℝ} (hp : Function.Injective p) (x : ι → Space d) :
    connectedKernel ι f x =
      (-1 : ℝ) ^ Fintype.card ι * ∑' t : MayerRatios.Tree ι, t.positioned f (x,p) := by sorry

/-- The triangular change of variables has unit Jacobian. -/
theorem incrementsPreserve [Fintype ι] (t : MayerRatios.Tree ι) (d : ℕ) :
    MeasurePreserving (t.increments (d := d)) volume volume := by sorry

/-- Distinct priorities have full measure. -/
theorem prioritiesInjective (ι : Type) [Fintype ι] :
    ∀ᵐ p ∂priorities ι, Function.Injective p := by sorry

/-- Normalization of the weighted displacement measure and priority average. -/
theorem positionedIntegral [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) (t : MayerRatios.Tree ι) :
    Integrable (t.positioned f) (volume.prod (priorities ι)) ∧
    (∫ z, t.positioned f z ∂volume.prod (priorities ι)) =
      mass f ^ Fintype.card ι * t.integralWeight f := by sorry

/-- Each connected graph and their finite signed sum have finite absolute integral. -/
theorem connectedIntegrable (ι : Type) [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ G ∈ connectedGraphs ι, Integrable (graphKernel f G) volume) ∧
      Integrable (connectedKernel ι f) volume := by sorry

/-- The pinned integral of the connected graph kernel equals the signed tree sum. -/
theorem connectedIntegral (ι : Type) [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) :
    (∫ x, connectedKernel ι f x ∂volume) =
      (-mass f) ^ Fintype.card ι * ∑' t : MayerRatios.Tree ι, t.integralWeight f := by sorry

/-- The signed connected graph definition equals the rooted tree definition at every order. -/
theorem graphMayer_eq_mayer {f : Space d → ℝ} (hf : Repulsive f) :
    graphMayer f = mayer f := by sorry

/-- Number of trees with prescribed root and n further labels, including the empty tree. -/
theorem cayley (ι : Type) [Fintype ι] :
    (∑' _t : MayerRatios.Tree ι, (1:ℝ)) * (Fintype.card ι+1:ℝ) =
      (Fintype.card ι+1:ℝ)^Fintype.card ι := by sorry

/-- Every increasing tree contributes its entire edge product. -/
theorem increasingBound {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (i : Fin d) (x : ι → Space d) (hx : Function.Injective fun v => pinned x v i) :
    (∑' t : MayerRatios.Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) ≤
      (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by sorry

/-- Hard rods give a simultaneous lower bound on the normalized coefficients. -/
theorem rodBound {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    (n+1:ℝ)^n / (2^n * n.factorial) ≤ rooted f n := by sorry

/-- Dimension-free bounds on the growth rate and activity radius. -/
theorem radiusInterval {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.exp 1 / 2 ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (Real.exp 1)⁻¹ ≤ mass f * radius f ∧ mass f * radius f ≤ 2 / Real.exp 1 := by sorry

/-- Version of the uniform ratio theorem for the signed connected graph integral. -/
theorem graphRatio :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (graphMayer f (n+2) / graphMayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by sorry

/-- Lower-neighbour cliques force equality when the root is the least vertex. -/
theorem increasingEq_of_lowerClique {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}
    (hf : Repulsive f) (i : Fin d) (x : ι → Space d)
    (hx : Function.Injective fun v => pinned x v i) (hroot : ∀ j, 0 < x j i)
    (hclique : ∀ u v w : Option ι, u ≠ v → pinned x u i < pinned x w i →
      pinned x v i < pinned x w i → 0 < f (pinned x u - pinned x w) →
      0 < f (pinned x v - pinned x w) → f (pinned x u - pinned x v) = 1) :
    (∑' t : MayerRatios.Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) =
      (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by sorry

/-- The exact one-dimensional exclusion coefficient and growth rate. -/
theorem hardRods {a : ℝ} (ha : 0 < a) :
    let f := fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0
    Repulsive f ∧ mass f = 2*a ∧
      (∀ n : ℕ, rooted f n = (n+1:ℝ)^n / (2^n * n.factorial)) ∧
      growth f = Real.exp 1 / 2 := by sorry

/-- Cutting after the first splittable level gives a renewal with nonnegative coefficients. -/
theorem gateRenewal {d : ℕ} {f g : Space d → ℝ} (hf : Repulsive f) (hg : Gate g) :
    ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ A 0 = (∫ x, f x * g x) / mass f ∧
      Renews (gated f g) A (rooted f) := by sorry

/-- Deleting the test particle compares the logarithmic derivatives for the two gates. -/
theorem gateRates {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (i : Fin d) :
    ∃ L M : ℕ → ℝ, LogRates (rooted f) L ∧ LogRates (halfSeries f i) M ∧
      (∀ n, 0 ≤ M n) ∧ ∀ n, M n + rooted f n / 2 ≤ L n := by sorry

/-- Coefficient form of U' ≥ U² + x U³/4. -/
theorem universalODE {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let u := rooted f
    convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1) := by sorry

/-- The renewal yields a comparison of every interval with the interval at the origin. -/
theorem renewalIntervals {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (k m : ℕ) :
    let v := fun n => rooted f n / growth f ^ n
    ∑ j ∈ Finset.range m, v (k+j) ≤ ∑ j ∈ Finset.range m, v j := by sorry

/-- Uniform control of the density series at the negative edge. -/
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

/-- The scaled radial profile is dominated by the hard-rod profile. -/
theorem radialProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (x : ℝ) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let z := x * stepSeries (rooted f) x
    let w := z / (2+z)
    edgePressure (rooted f) x ≤ 2*w ∧ w * Real.exp (1-w) ≤ x * growth f := by sorry

/-- Absolute mass in the tail at the radius of convergence. -/
theorem pressureTail {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (N : ℕ) (hN : 1 ≤ N) :
    let r := (growth f)⁻¹
    edgePressure (rooted f) r -
      (∑ n ∈ Finset.range N, rooted f n * r^(n+1) / (n+1:ℝ)) ≤
      6 / Real.sqrt N := by sorry

/-- An interval of density coefficients has at most square-root mass. -/
theorem localMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (k m : ℕ) :
    ∑ j ∈ Finset.range m, rooted f (k+j) / growth f ^ (k+j) ≤
      20 * Real.sqrt m := by sorry

/-- Pointwise decay at the radius, uniformly in the model. -/
theorem densityDecay :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ,
      rooted f n / growth f ^ n * Real.sqrt (Real.sqrt (n+1:ℝ)) ≤ K := by sorry

/-- Group configurations by the component of a distinguished particle. -/
theorem volumeRecursion {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    gasCoeff f D 0 = 1 ∧
    (∀ n : ℕ, 0 ≤ gasCoeff f D n ∧
      gasCoeff f D n ≤ (volume.real D)^n / n.factorial) ∧
    LogRates (gasCoeff f D) (fun j => (j+1:ℝ)*clusterCoeff f D (j+1)) := by sorry

/-- Finite-volume connected coefficients are dominated by the infinite-volume ones. -/
theorem volumeBound {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (n : ℕ) :
    |clusterCoeff f D n| ≤ volume.real D * |mayer f n| := by sorry

/-- Coefficientwise pressure in growing boxes. -/
theorem volumeLimit {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    Tendsto (fun N => clusterCoeff f (cube d N) n / (N:ℝ)^d) atTop
      (𝓝 (graphMayer f n)) := by sorry

/-- Finite regions have a zero-free closed disk, including the critical circle. -/
theorem volumeExp {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (z : ℂ) (hz : ‖z‖ ≤ radius f) :
    Summable (fun n => (gasCoeff f D n : ℂ) * z^n) ∧
    Summable (fun n => (clusterCoeff f D n : ℂ) * z^n) ∧
    gasSum f D z = Complex.exp (clusterSum f D z) ∧ gasSum f D z ≠ 0 ∧
    Real.exp (-(2*volume.real D / mass f)) ≤ ‖gasSum f D z‖ := by sorry

/-- Thermodynamic limit of the branch of the logarithm with value zero at the origin. -/
theorem bulkPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let P := fun z : ℂ => ∑' n, (mayer f n : ℂ) * z^n
    (∀ z : ℂ, ‖z‖ ≤ radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    TendstoUniformlyOn (fun N z => clusterSum f (cube d N) z / (N:ℂ)^d)
      P atTop {z : ℂ | ‖z‖ ≤ radius f} := by sorry

/-- The loss in the logarithmic coefficients is strict at order three. -/
theorem logLoss {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ L : ℕ → ℝ, LogRates (rooted f) L ∧
    (∀ n, 0 ≤ L n ∧ L n ≤ (n+1:ℝ)*rooted f n) ∧ L 2 < 3*rooted f 2 := by sorry

/-- Quantitative strictness of the tree upper bound, including triangle-free supports. -/
theorem strictGrowth {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    let h := (3/2-u 2) / Real.exp 1^2 + (2*u 2-u 3-1/3) / Real.exp 1^3
    0 < h ∧ growth f ≤ Real.exp (1-h) ∧ growth f < Real.exp 1 := by sorry

/-- Growth changes continuously when the interaction is softened. -/
theorem soften {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let F := fun t : ℝ => growth (fun x => t * f x)
    ContinuousOn F (Set.Ioc 0 1) ∧ Tendsto F (𝓝[>] 0) (𝓝 (Real.exp 1)) := by sorry

/-- The exact range is realized in dimension one. -/
theorem growthRange :
    {a : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ a = growth f} =
      Set.Ico (Real.exp 1 / 2) (Real.exp 1) := by sorry

/-- A strict gap in the triangle comparison forces strict radial bounds. -/
theorem strictRod {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : 9/8 < rooted f 2) :
    Real.exp 1 / 2 < growth f ∧ edgePressure (rooted f) (growth f)⁻¹ < 2 := by sorry

/-- Equality in the triangle bound forces an interval, up to null sets. -/
theorem triangleRigidity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : rooted f 2 = 9/8) :
    d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0 := by sorry

/-- The rod equation in coefficients. -/
theorem rodRecursion {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
    let q := fun j : ℕ => u j / (j+1:ℝ)
    u n = q n + forward (convolution q u) n / 2 := by sorry

/-- The equation of state for rods at negative activity, including its endpoint. -/
theorem rodPressure {a : ℝ} (ha : 0 < a) :
    let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
    let q := edgePressure u
    (∀ x : ℝ, 0 ≤ x → x < 2 / Real.exp 1 →
      q x = x * Real.exp (q x / 2) ∧ x * stepSeries u x * (1-q x/2) = q x) ∧
    q (2 / Real.exp 1) = 2 := by sorry

/-- Equivalent equality cases in the coefficient, growth and critical pressure bounds. -/
theorem rodEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let eq := d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0
    (rooted f 2 = 9/8 ↔ eq) ∧
    (growth f = Real.exp 1 / 2 ↔ eq) ∧
    (edgePressure (rooted f) (growth f)⁻¹ = 2 ↔ eq) := by sorry

/-- The grand partition function on a union is at most the product. -/
theorem domainUnion {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D E : Set (Space d)} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤) (t : ℝ) :
    realPartition f (D ∪ E) t ≤ realPartition f D t * realPartition f E t := by sorry

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by sorry

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by sorry

/-- The hard-sphere interaction satisfies the assumptions. -/
theorem sphereRepulsive : Repulsive hardCore := by sorry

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

/-- Adding repulsion increases the absolute coefficients and decreases the radius. -/
theorem orderedBonds {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) :
    raw f ≤ raw g ∧ radius g ≤ radius f := by sorry

/-- Radius comparison for extra interaction of prescribed total mass. -/
theorem addedMass {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) :
    limitingRadius f (mass g - mass f) ≤ radius g := by sorry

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

/-- Universal comparison with hard rods, including changes in both directions. -/
theorem radiusChange {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (w : ℝ) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    let H := ∫ x, max (g x - f x) 0
    radius f * w * Real.exp (1-w-2*(H/mass f)*w/(1-w)) ≤ radius g := by sorry

open Packing

/-- The thermodynamic conclusion from the packing and contact volume inequalities. -/
theorem highPressure {C : ℝ} (hC : 0 < C) {K : ℕ}
    (packing : ∀ k ≥ K, ∀ t : ℝ, (k:ℝ)^10 ≤ t →
      gain k - C*Real.log k/k ≤ excess t)
    (covering : ∀ᶠ t in atTop, excess t ≤ gain (scale t) +
      C * (Real.log t)^2 / scale t)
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

/-- Keeping the exclusion between the first children at an ordered pair's branch point. -/
theorem pairBranch {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let c := fun j : ℕ => (j+1:ℝ) * rooted f j
    let α := 2 * (rooted f 2 - 1)
    (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
      α * forward (convolution (convolution c c) c) n := by sorry

/-- A lower bound on the cumulative susceptibility at the critical radius. -/
theorem markedMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    H - (2*r*H^2 + α*r^2*H^3)/(N+1:ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (j+1:ℝ) * rooted f j * r^j := by sorry

/-- Divergence and the lower radial exponent of the susceptibility. -/
theorem markedEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    let χ := stepSeries (fun j : ℕ => (j+1:ℝ) * rooted f j)
    Tendsto χ (𝓝[<] r) atTop ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r-x)*χ x^2*(2*α*r+δ) := by sorry

/-- A dimension-dependent differential bound throughout the positive radial interval. -/
theorem dimensionODE {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < (growth f)⁻¹ →
      ∃ a : ℝ, HasDerivAt (stepSeries (rooted f)) a x ∧
        c * (stepSeries (rooted f) x)^(d+2) ≤ a := by sorry

/-- Radial bound and critical tail at fixed dimension and interaction. -/
theorem dimensionEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let u := rooted f
    ∃ B : ℝ, 0 < B ∧
      (∀ x : ℝ, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ B) ∧
      ∀ N : ℕ, 1 ≤ N →
        (edgePressure u r - ∑ n ∈ Finset.range N, u n * r^(n+1) / (n+1:ℝ))^(d+1) *
          (N:ℝ)^d ≤ B := by sorry

/-- Pointwise decay at the dimension-dependent exponent. -/
theorem dimensionDecay {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      (rooted f n / growth f ^ n)^(2*(d+1)) * (n+1:ℝ)^d ≤ B := by sorry

/-- Quantitative lower bound for the absolute pressure at the critical activity. -/
theorem pressureFloor {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    1/2 + 2/3 * (r - (Real.exp 1)⁻¹) ≤ edgePressure (rooted f) r := by sorry

/-- Comparison with the unrooted Cayley series, followed by the radial tail. -/
theorem pressureCeiling {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    edgePressure u (Real.exp 1)⁻¹ ≤ 1/2 ∧
      edgePressure u (growth f)⁻¹ ≤ 1/2 + 2 * Real.sqrt (2 * (1 - growth f / Real.exp 1)) := by sorry

/-- The full interval of limiting absolute pressures occurs already on the line. -/
theorem edgeRange :
    {p : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ p = edgePressure (rooted f) (growth f)⁻¹} =
      Set.Ioc (1/2) 2 := by sorry

/-- Uniform modulus of the logarithmic activity radius on a fixed mass class. -/
theorem holderRadius {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hm : mass g = mass f)
    {q : ℝ} (hq : 0 ≤ q) (h : (∫ x, |g x - f x|) ≤ q^3 * mass f) :
    |Real.log (radius g) - Real.log (radius f)| ≤ (3/2:ℝ)*q^2 := by sorry

/-- The constant and exponent are sharp already in one dimension and at arbitrarily short scales. -/
theorem sharpHolder {a b : ℝ} (ha : a < 3/2) (hb : 0 < b) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      ∃ q ∈ Set.Ioo (0:ℝ) b, (∫ x, |g x - f x|) ≤ q^3 ∧
        a*q^2 < Real.log (radius f) - Real.log (radius g) := by sorry

/-- Additive energy is positive at positive mass. -/
theorem energyPos {d : ℕ} {h : Space d → ℝ} (hh : Repulsive h) :
    0 < energy h := by sorry

/-- Uniform bound on a mixed triangle, also after translation of a vertex. -/
theorem mixedTriangle {d : ℕ} {F h : Space d → ℝ} (hF : Repulsive F) (hh : Repulsive h)
    {C : ℝ} (hc : mass F ≤ C) (v : Space d) :
    (∫ u, F u * (∫ b, h b * F (u + v + b))) ≤
      Real.sqrt (C * Real.sqrt (energy h * C^3)) := by sorry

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

/-- A coefficient of any order beyond the rooted pair detects the rod extremizer. -/
theorem coefficientEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {n : ℕ} (hn : 2 ≤ n) :
    rooted f n = (n+1:ℝ)^n / (2^n * n.factorial) ↔
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0 := by sorry

/-- Replacing an exclusion by two separated translates of a contraction. -/
theorem splitExclusion {d : ℕ} (i : Fin d) {b : Space d → ℝ} (hb : Repulsive b)
    (he : ∀ x, b x = 0 ∨ b x = 1)
    {R : ℝ} (hR : 0 < R) (hr : ∀ x : Space d, R < |x i| → b x = 0) :
    ∃ c : Space d → ℝ, Repulsive c ∧ (∀ x, c x = 0 ∨ c x = 1) ∧
      (∀ x : Space d, 5*R < |x i| → c x = 0) ∧
      mass c = mass b ∧ energy c = 3/4 * energy b := by sorry

/-- Filling an interaction to one inside an exclusion of sufficient volume. -/
theorem fillExclusion {d : ℕ} (i : Fin d) {f b : Space d → ℝ}
    (hf : Repulsive f) (hb : Repulsive b) (he : ∀ x, b x = 0 ∨ b x = 1)
    {R : ℝ} (hR : 0 < R) (hr : ∀ x : Space d, R < |x i| → b x = 0)
    {H : ℝ} (hH : 0 < H) (hm : mass f + H ≤ mass b) :
    ∃ g : Space d → ℝ, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧
      (∀ x, g x = f x ∨ g x = 1) ∧ energy (g-f) ≤ energy b := by sorry

/-- The infimum is unchanged when adding only hard exclusions. -/
theorem hardInfimum {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    IsGLB {R | ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧
      (∀ x, g x = f x ∨ g x = 1) ∧ R = radius g} (limitingRadius f H) := by sorry

/-- Sharp fixed-mass modulus for pure exclusions. -/
theorem sharpExclusions {a b : ℝ} (ha : a < 3/2) (hb : 0 < b) :
    ∃ f g : Space 1 → ℝ, Repulsive f ∧ Repulsive g ∧ mass f = 1 ∧ mass g = 1 ∧
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, g x = 0 ∨ g x = 1) ∧
      ∃ q ∈ Set.Ioo (0:ℝ) b, (∫ x, |g x - f x|) ≤ q^3 ∧
        a*q^2 < Real.log (radius f) - Real.log (radius g) := by sorry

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

/-- Separated copies of a free cube give the thermodynamic surface bound. -/
theorem cubeSurface (L : ℕ) (hL : 0 < L) (t : ℝ) :
    let p := physicalPressure hardCore t
    p ≤ boxPressure hardCore L t ∧
      boxPressure hardCore L t ≤ (1 + 1 / (L:ℝ))^3 * p := by sorry

/-- The pressure correction for growing free cubes when activity also varies. -/
theorem cubeExcess {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun j => t j / (L j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => logPartition hardCore (cube 3 (L j)) (t j) / Counts.speed (L j)
      - t j + 3 * Real.log (t j) + 3) atTop (𝓝 γ) := by sorry

/-- Exponential tilting of fixed-count integrals gives the deficit large deviation
principle whenever the pressure asymptotic holds at each positive multiple of t. -/
theorem countDeviations {Q : ℕ → ℕ → ℝ} (hq : ∀ j n, 0 ≤ Q j n)
    (hzero : ∀ j, 0 < Q j 0)
    (hsum : ∀ j, ∀ s : ℝ, Summable fun n => Q j n * Real.exp s ^ n)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    {γ : ℝ} (hp : ∀ c : ℝ, 0 < c →
      Tendsto (fun j => Real.log (Counts.grand (Q j) (c*t j)) / a j
        - c*t j + 3 * Real.log (c*t j) + 3) atTop (𝓝 γ)) :
    Counts.largeDeviations Q a t := by sorry

/-- The free-cube count law for hard spheres, conditional on the bulk pressure limit. -/
theorem sphereDeviations {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun j => t j / (L j:ℝ)) atTop (𝓝 0)) :
    Counts.largeDeviations (fun j => gasCoeff hardCore (cube 3 (L j)))
      (fun j => Counts.speed (L j)) t := by sorry

/-- Independent displacements within mutually separated site regions, including
all assignments of labels. -/
theorem siteVolume {n : ℕ} {D : Set (Space 3)} (hD : MeasurableSet D)
    (hV : volume D ≠ ⊤) (U : Fin n → Set (Space 3))
    (hU : ∀ i, MeasurableSet (U i)) (hs : ∀ i, U i ⊆ D)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, 1 ≤ ∑ l, (x l - y l)^2) :
    (∏ i, volume.real (U i)) ≤ gasCoeff hardCore D n := by sorry

/-- The even or odd sublattice in a free cube provides an explicit trial volume. -/
theorem freeTrial {L j : ℕ} (hL : 0 < L) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hroom : (j:ℝ) + u ≤ Real.sqrt 2 * L) :
    let N := ((j+1)^3+1)/2
    (u / (100 * L))^(3*N) ≤ gasCoeff hardCore (cube 3 L) N := by sorry

/-- In free cubes the pressure asymptotic in the bulk implies an exact criterion
for the deficit large deviation principle. -/
theorem sphereThreshold {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Counts.largeDeviations (fun j => gasCoeff hardCore (cube 3 (L j)))
        (fun j => Counts.speed (L j)) t ↔
      Tendsto (fun j => t j / (L j:ℝ)) atTop (𝓝 0) := by sorry

/-- The unique maximizer is characterized by the stationarity equation. -/
theorem maximumProfile {τ : ℝ} (ht : 0 < τ) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, (1-w)^3 = 2*τ*w ∧
      responseFactor τ w = responseProfile τ ∧
      ∀ v ∈ Set.Ioo (0:ℝ) 1, v ≠ w → responseFactor τ v < responseFactor τ w := by sorry

/-- Leading loss of radius as the relative change tends to zero from the right. -/
theorem profileLimit :
    Tendsto (fun q : ℝ => (1-responseProfile (q^3/2))/q^2) (𝓝[>] 0) (𝓝 (3/2)) := by sorry

/-- Positive surplus beyond the third rod coefficient forces a strict radial inequality. -/
theorem strictProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : 9/8 < rooted f 2) (x : ℝ) (hx : 0 < x) (hr : x < (growth f)⁻¹) :
    let z := x * stepSeries (rooted f) x
    let w := z / (2+z)
    w * Real.exp (1-w) < x * growth f := by sorry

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


/-- Positive binomial expansion of the rooted coefficients at their growth scale. -/
theorem leafMixture {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let t := 65536 * Real.exp (-(1/65536)) * (growth f)⁻¹
    ∃ a : ℕ × ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i.1 + 1 < i.2 → a i = 0) ∧
      (∀ n, HasSum (term t a n) ((growth f)⁻¹ ^ n * rooted f n)) ∧
      ∀ n, rare t (1/16384) a n ≤ 4 * Real.exp (-(1/524288))^n := by sorry

/-- The rooted series extends across its circle except at positive normalized argument one. -/
theorem angularContinuation {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun n => (((growth f)⁻¹ ^ n * rooted f n : ℝ) : ℂ) * z^n) (F z)) ∧
      ∀ z : ℂ, ‖z‖ < 1 + (1-z.re/‖z‖)/2^35 → DifferentiableAt ℂ F z := by sorry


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


/-- Higher differences on the exponential growth scale, uniformly over all interactions. -/
theorem differenceBounds (l : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      let v := fun i => (growth f)⁻¹ ^ i * rooted f i
      |difference l v n| ≤ K * v n * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ))^l := by sorry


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

/-- A positive Hankel functional from a repulsive gas is strictly positive on nonzero squares. -/
theorem strictHankel {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (moment f) k c)
    (m : ℕ) (a : Fin m → ℝ) (ha : a ≠ 0) :
    0 < hankel (moment f) m a := by sorry

/-- No finite initial block certifies Hankel positivity, even within this family. -/
theorem lateFailure (m : ℕ) :
    ∃ b ∈ Set.Icc (4:ℝ) 6, Repulsive (shell b) ∧
      (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment (shell b)) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment (shell b)) k c < 0 := by sorry


/-- Arbitrarily late failure for smooth, even, compactly supported nonnegative potentials. -/
theorem smoothFailure (m : ℕ) :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ (∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (moment f) m c) ∧
      ∃ k > m, ∃ c : Fin k → ℝ, hankel (moment f) k c < 0 := by sorry


/-- No single analytic pressure on the upper and right half-planes extends the physical law. -/
theorem nonrealObstruction :
    ∀ᶠ L : ℝ in atTop,
      let b := 3 * (1 + Real.exp (-L) / L)
      Repulsive (shell b) ∧
      ¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
        ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell b) t : ℂ) := by sorry


/-- A shifted negative square for the gas with a gap of width one. -/
theorem shiftedFailure :
    ∃ c : Fin 21 → ℝ, hankel (fun n => moment (shell 4) (n+1)) 21 c < 0 := by sorry

/-- A negative shifted square forces a positive density of nonreal zeros.
The factorization records multiplicities. The indicated zeros are confined to a compact
set disjoint from the real axis, in cubes of integer side length. -/
theorem nonrealZeros {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {m : ℕ} (c : Fin m → ℝ) (h : hankel (fun n => moment f (n+1)) m c < 0) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, ∃ ζ : Fin k → ℂ, ∃ G : ℂ → ℂ,
        Differentiable ℂ G ∧ (∀ z, gasSum f (cube d N) z = G z * ∏ i, (1 - z / ζ i)) ∧
        a * (N:ℝ)^d ≤ ((univ.filter (fun i => ζ i ∈ K)).card : ℝ) := by sorry

/-- Smooth finite potentials can have a shifted negative square. -/
theorem smoothShifted :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧ ∃ c : Fin 21 → ℝ, hankel (fun n => moment f (n+1)) 21 c < 0 := by sorry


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

/-- Even without imposing a bound on the entries, the gap example fails. -/
theorem gapNoJacobi (J : ℕ → ℕ → ℝ)
    (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0) :
    ¬ ∀ n, firstColumn J n 0 = moment (shell 4) n := by sorry


/-- Continuation of the normalized rooted series given a positive mixture and its exceptional tail. -/
theorem binomialContinuation {t c B q : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}
    (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ n, HasSum (term t a n) (v n))
    (cap : ∀ n, v n ≤ 1) (hr : ∀ n, rare t c a n ≤ B * q^n) :
    ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (v n : ℂ) * z^n) (F z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → DifferentiableAt ℂ F z) ∧
      ∀ z : ℂ, q * ‖z‖ < 1 →
        (∃ α : ℝ, 0 < α ∧ ‖z‖ < Real.exp (α*c) ∧
          ‖1 + t*z‖ < (1+t)*Real.exp (-α)) → DifferentiableAt ℂ F z := by sorry

/-- The first nontrivial coefficient has an absolute gap from one. -/
theorem initialGrowth {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    rooted f 0 = 1 ∧ rooted f 1 = 1 ∧ 9/8 ≤ rooted f 2 := by sorry

/-- Concatenation and a balanced cut for the rooted continuum integral. -/
theorem treeBounds {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) ∧
    (∀ n : ℕ, 2 ≤ n →
      rooted f n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * rooted f i * rooted f (n-i)) := by sorry

/-- The downward curvature of log coefficients is uniformly bounded at scale 1/n. -/
theorem curvature :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      (rooted f (n+1))^2 ≤ Real.exp (A / (n+1:ℝ)) * rooted f n * rooted f (n+2) := by sorry

/-- Finite enclosures of the exponential growth constant. -/
theorem growthBounds {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.sqrt (9/8) ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (∀ n : ℕ, 1 ≤ rooted f n ∧ rooted f n ≤ growth f ^ n) ∧
    (∀ K : ℕ, 0 < K → ∃ j : ℕ, K < 3*j ∧ j ≤ K ∧
      Real.log (growth f) ≤ Real.log (rooted f j) / j + allowance K) ∧
    ∀ n : ℕ, 1 ≤ n → n * Real.log (growth f) - Real.log (rooted f n) ≤
      (1 + Real.log n / Real.log (3/2)) * (6 * Real.log (n+1:ℝ) + 5) := by sorry

/-- Uniform ratio theorem across all dimensions and all repulsive Mayer functions. -/
theorem universalRatio :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (mayer f (n+2) / mayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by sorry

/-- The activity radius and the limit of the consecutive coefficient ratio. -/
theorem activityLaw {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧
    Tendsto (fun n => mayer f (n+2) / mayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (mayer f n : ℂ) * z^n)) := by sorry

theorem mixture_window {t c ε : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ} {n J : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (cap : ∀ l, v l ≤ 1) (hJ : 24 * (J : ℝ) ≤ ε * t * c * n) (hn : J ≤ n) :
    v (n + 1) ≤ (1 + ε) * v n + rare t c a (n + 1) + ((1 + ε / 2) ^ J)⁻¹ ∧
    v n ≤ (1 + ε) * v (n + 1) + rare t c a n + ((1 + ε / 2) ^ J)⁻¹ := by sorry

theorem mayer_ratio {R t c q : ℝ} {a : ℕ × ℕ → ℝ} {b : ℕ → ℝ}
    (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ l, HasSum (term t a l) (normalized R b l))
    (pos : ∀ n, 0 < normalized R b n) (cap : ∀ n, normalized R b n ≤ 1)
    (split : ∀ i j, normalized R b i * normalized R b j ≤ normalized R b (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < normalized R b n)
    (hq : 0 < q) (hq' : q < 1)
    (hr : ∀ᶠ n in atTop, rare t c a n ≤ q ^ n) :
    Tendsto (fun n => b (n + 2) / b (n + 1)) atTop (𝓝 (-R⁻¹)) := by sorry

theorem scale_bound {v : ℕ → ℝ} {K : ℕ}
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hK : 1 ≤ K) :
    ∃ j : ℕ, K < 3 * j ∧ j ≤ K ∧ 0 ≤ rate v j ∧ rate v j ≤ allowance K := by sorry

theorem log_square_loss {v : ℕ → ℝ} {n : ℕ}
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hn : 1 ≤ n) :
    -Real.log (v n) ≤
    (1 + Real.log n / Real.log (3 / 2)) * (6 * Real.log (n + 1 : ℝ) + 5) := by sorry

theorem critical_mass {f : ℕ → ℝ} {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hf : ∀ i, 0 ≤ f i)
    (critical : ∀ z : ℝ, 1 < z → ¬ Summable (fun j => f j * z ^ j))
    (branch : ∀ j : ℕ, (j + 1 : ℝ) * f (j + 1) ≤ a * convolution f f j +
      b * forward (convolution (convolution f f) f) j) (N : ℕ) :
    H - (a * H ^ 2 + b * H ^ 3) / (N + 1 : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), f i := by sorry

theorem susceptibility {χ D : ℝ → ℝ} {r α : ℝ}
    (ha : 0 ≤ α) (hlim : Tendsto χ (𝓝[<] r) atTop)
    (hd : ∀ᶠ x in 𝓝[<] r, HasDerivAt χ (D x) x ∧
      D x ≤ 2 * χ x ^ 2 + α * x * χ x ^ 3) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r - x) * χ x ^ 2 * (2 * α * r + δ) := by sorry

theorem edge_bound {a r c : ℝ} {d : ℕ} {Q U D : ℝ → ℝ}
    (har : a < r) (hd : 1 ≤ d) (hc : 0 < c)
    (hQ : ∀ t ∈ Set.Ico a r, 0 < Q t ∧ Q t ≤ U t)
    (hQ' : ∀ t ∈ Set.Ico a r, HasDerivAt Q (U t) t)
    (hU' : ∀ t ∈ Set.Ico a r, HasDerivAt U (D t) t)
    (ode : ∀ t ∈ Set.Ico a r, c * U t ^ (d + 2) ≤ D t * Q t ^ d) :
    ∃ B > 0, ∀ t ∈ Set.Ico a r,
      Q t ≤ B ∧ (r - t) * U t ^ (d + 1) * ((d : ℝ) + 1) * c ≤ B ^ d := by sorry

theorem encode_errors {ι : Type*} (s : Finset ι) (d L : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (hd : ∀ e ∈ s, 0 ≤ d e) (hL : ∀ e ∈ s, -d e ≤ L e) :
    (∀ e ∈ s, 1 / k < 2 / k + (⌊k * d e⌋₊ : ℝ) / k + L e) ∧
    ∑ e ∈ s, (⌊k * d e⌋₊ : ℝ) ≤ k * ∑ e ∈ s, d e := by sorry

theorem layer_peak {h j : ℕ} {v V ε : ℝ} (a : ℕ → ℝ)
    (hh : 8 ≤ h) (hj : j < h) (hv : 0 ≤ v) (he : 0 ≤ ε)
    (ha : ∀ i < h, 0 ≤ a i)
    (strip : ∀ i < h, i < 2 ∨ h - 2 ≤ i → a i ≤ ε)
    (mean : ∑ i ∈ Finset.range h, a i = h * v)
    (variation : ∑ i ∈ Finset.Ico 2 (h - 3), |a (i + 1) - a i| ≤ V) :
    a j ≤ v + 8 * v / h + ε + V := by sorry

theorem block_cost {ι : Type*} (s : Finset ι) (a b ψ : ι → ℝ)
    (M budget variation : ℝ) (hM : 1 ≤ M)
    (ha : ∀ i ∈ s, 0 < meanOffset (a i) (ψ i))
    (hb : ∑ i ∈ s, M * meanOffset (b i) (ψ i) ≤ budget)
    (hv : ∑ i ∈ s, M * (a i - b i) ≤ variation) :
    ∑ i ∈ s, 3 * (M - 1) * Real.log (meanOffset (a i) (ψ i))
      ≤ 3 * budget + 3 / 2 * variation - 3 * M * s.card + 3 * s.card := by sorry

theorem pressure_limit {g e d : ℕ → ℝ} {Q : ℝ → ℝ} {k : ℝ → ℕ} {K : ℕ}
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (reach : ∀ T : ℝ, ∀ᶠ j in atTop, ∃ t ≥ T, k t = j)
    (current : ∀ᶠ t in atTop, |Q t - g (k t)| ≤ d (k t))
    (lower : ∀ i ≥ K, ∀ᶠ t in atTop, g i - e i ≤ Q t)
    (compare : ∀ i ≥ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, g j ≤ g i + e i + δ) :
    ∃ γ : ℝ, Tendsto g atTop (𝓝 γ) ∧ Tendsto Q atTop (𝓝 γ) ∧
      (∀ i ≥ K, |g i - γ| ≤ e i) ∧ (∀ᶠ t in atTop, |Q t - γ| ≤ e (k t) + d (k t)) := by sorry

theorem secant_bound {f : ℝ → ℝ} {t r u e c : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hs : u ≤ 1 / 2) (support : ∀ s, f t + (s - t) * r ≤ f s)
    (middle : c - e ≤ f t - t + 3 * Real.log t)
    (plus : f ((1 + u) * t) - (1 + u) * t + 3 * Real.log ((1 + u) * t) ≤ c + e)
    (minus : f ((1 - u) * t) - (1 - u) * t + 3 * Real.log ((1 - u) * t) ≤ c + e) :
    u * |t * (1 - r) - 3| ≤ 6 * u ^ 2 + 2 * e := by sorry

theorem density_limit {f r : ℝ → ℝ} {c : ℝ}
    (hp : Tendsto (fun t => f t - t + 3 * Real.log t) atTop (𝓝 c))
    (support : ∀ᶠ t in atTop, ∀ s, f t + (s - t) * r t ≤ f s) :
    Tendsto (fun t => t * (1 - r t)) atTop (𝓝 3) := by sorry

theorem residual_bound (D y h : ℕ → ℝ) (N : ℕ) (h₀ : D 0 = 0)
    (hd : ∀ i, 0 ≤ D i) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, y (i + 1) ≤ y i) :
    |(∑ i ∈ Finset.range N, (D (i + 1) - D i) * (y i * h i)) - D N * y N * h N| ≤
    ∑ i ∈ Finset.range N, D (i + 1) *
      (y i * |h i - h (i + 1)| + (y i - y (i + 1)) * |h (i + 1)|) := by sorry

theorem weighted_to_mean (a : ℕ → ℝ) {L c : ℝ}
    (series : Tendsto (fun n => ∑ j ∈ Finset.range n, (a j - c) / ((j : ℝ) + 1))
      atTop (𝓝 L)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 c) := by sorry

theorem interval_bound (a : ℕ → ℝ) {L : ℝ}
    (mean : Tendsto (fun n => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) atTop (𝓝 L)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ m ≤ n,
      |(∑ j ∈ Finset.Ico m n, a j) - ((n : ℝ) - m) * L| ≤ δ * (n : ℝ) := by sorry

theorem entropy_tangent {x y T h D K L C : ℝ}
    (hy : 0 < y) (hx : y ≤ x) (hd : 0 ≤ D)
    (bound : x * (T + h) ≤ y * (T + 1 - Real.log y - L + D))
    (line : x * K + (y - x) * C ≤ y * L)
    (slope : Real.log x + C ≤ T) :
    h + Real.log x + K - 1 ≤ D := by sorry

theorem deficit_tail {B : ℕ → ℝ} {L : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4)
    (h₅ : 4 ^ 4 * 0.1096 ≤ B 5) (h₆ : 4 ^ 5 * 0.01 ≤ B 6)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, correction B i) atTop (𝓝 L))
    (entropy : L ≤ 1 - 0.779 + 3 * Real.log 3) :
    ∃ T : ℝ, 0.386 < T ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, -correction B (5 + i)) atTop (𝓝 T) := by sorry

theorem negative_tail {B : ℕ → ℝ} {L T : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4) (h₅ : 4 ^ 4 * 0.1096 ≤ B 5)
    (h₆ : 39 ≤ B 6) (h₇ : 52 ≤ B 7) (h₈ : 55 ≤ B 8)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, probe B i) atTop (𝓝 L))
    (entropy : L ≤ 1 + 3 * Real.log 37 - 0.779)
    (negative : Tendsto (fun n => ∑ i ∈ Finset.range n, max 0 (-probe B (7 + i)))
      atTop (𝓝 T)) :
    0.020 < T := by sorry

end MayerRatiosChallenge
