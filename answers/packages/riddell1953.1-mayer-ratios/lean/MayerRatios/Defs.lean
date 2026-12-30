module

public import MayerRatios.Canonical
public import MayerRatios.GapModels

@[expose] public section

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

variable {d : ℕ} {ι : Type}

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

/-- Hard core of length one, with weight p up to the outer edge of the barrier. -/
def barrier (h p : ℝ) (x : Space 1) : ℝ :=
  if |x 0| < 1 then 1 else if |x 0| < 1+h then 1-p else 0

/-- The number of zeros on a set is bounded below using entire divisibility. -/
def zerosAtLeast (Z : ℂ → ℂ) (K : Set ℂ) (u : ℝ) : Prop :=
  ∃ k : ℕ, u ≤ k ∧ ∃ ζ : Fin k → ℂ, (∀ i, ζ i ∈ K) ∧
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, Z z = G z * ∏ i, (z - ζ i)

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
