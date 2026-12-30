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
public import Mathlib.Tactic

@[expose] public section

/-!
# When do repulsive gases admit a real symmetric matrix representation?
-/

-- BEGIN SHARED DEFINITIONS
namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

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

/-- A hard core together with a separated forbidden interval of distances. -/
def shell (b : ℝ) (x : Space 1) : ℝ :=
  if |x 0| < 3 ∨ b ≤ |x 0| ∧ |x 0| < 6 then 1 else 0

/-- Signed rooted coefficients without a change of length scale. -/
def moment {d : ℕ} (f : Space d → ℝ) (n : ℕ) :=
  (-1:ℝ)^n * (n+1:ℝ) * graphMayer f (n+1)

/-- The matrix on monomials of degree less than n, evaluated on a square. -/
def hankel (u : ℕ → ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * u (i.val + j.val)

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

namespace GapMatricesChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

variable {d : ℕ}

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

/-- Orthonormal polynomials give a bounded symmetric tridiagonal representation. -/
theorem monotoneJacobi {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ J, JacobiModel (moment (thresholdGas τ)) (radius (thresholdGas τ))⁻¹ J := by sorry

/-- Analytic continuation of the pressure to the plane cut at the negative activity edge. -/
theorem monotonePressure {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ P : ℂ → ℂ,
      AnalyticOnNhd ℂ P {z | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re} ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ < radius (thresholdGas τ) →
        HasSum (fun n => (graphMayer (thresholdGas τ) n : ℂ)*z^n) (P z) := by sorry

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

/-- Even without imposing a bound on the entries, the gap example fails. -/
theorem gapNoJacobi (J : ℕ → ℕ → ℝ)
    (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0) :
    ¬ ∀ n, firstColumn J n 0 = moment (shell 4) n := by sorry

/-- An explicit pair of facing triples detects any failure of midpoint log concavity. -/
theorem sixSiteObstruction {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hf : ¬∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) :
    ∃ x h d t : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 1 ≤ d ∧ d < 1+h ∧
      0 < τ.real (Set.Iic d) ∧ 0 < t ∧
      let w := t^2 * τ.real (Set.Iic d)
      let A : List (ℝ × ℝ) := [(-d,t),(-h,w),(0,t),(x,t),(x+h,w),(x+d,t)]
      let μ : Measure (Space 1) :=
        (A.map fun p => ENNReal.ofReal p.2 • Measure.dirac (fun _ : Fin 1 => p.1)).sum
      ∃ z : ℂ, 0 < z.im ∧
        (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
          ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 := by sorry

end GapMatricesChallenge
