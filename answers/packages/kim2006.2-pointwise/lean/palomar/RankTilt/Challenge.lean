module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rank estimates for the Steger and Wormald sampler

An order is a bijection from ranks to sites. At time t the live sites have ranks below
t in zero-based indexing. The pair law gives a lower bound on the partition function
for a regular contact graph split into incident pairs at each end of the middle site.
The smooth law bounds the complementary error using restricted Bernoulli moments,
simultaneous prescribed ranks and displacement of the final set. The scale estimates
measure all losses with the logarithmic parameters specified in pointData.
For the degree series, criticalOptimization identifies the attained extremum,
criticalBracket encloses its multiplier, and typicalProfiles controls even profiles.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RankTilt

/-- Density difference for simultaneous swaps. -/
def mixed {V : Type} (σ τ : Equiv.Perm V) (w : V → ℝ) (x : V) : ℝ :=
  w x - w (σ x) - w (τ x) + w (σ (τ x))
/-- The finite exponential partition sum at inverse temperature b. -/
def partition {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) : ℝ := ∑ x, Real.exp (b * F x)
/-- Law obtained by exponential reweighting of uniform orders. -/
def tilted {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ :=
  Real.exp (b * F x) / partition F b
/-- Mean of a statistic under the tilted law. -/
def mean {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (g : Ω → ℝ) : ℝ := ∑ x, tilted F b x * g x
/-- Orders whose labels agree with an assignment on the specified ranks. -/
def assigned {Ω I V : Type} [Fintype Ω] (label : Ω → I → V)
    (U : Finset I) (a : I → V) : Finset Ω :=
  univ.filter fun x => ∀ i ∈ U, label x i = a i

/-- A choice of displacements for each assigned order. Distinct images allow the
input to be recovered. The change of log likelihood is paid for by a constant and
a sum of nonnegative local charges on the image. -/
def exchanges {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ) (A : Finset Ω) (q : ℕ) : Prop :=
  ∃ (dest : Ω → Finset D) (move : Ω → D → Ω) (B C : ℝ) (y : I → V → ℝ),
    0 < B ∧ 0 ≤ C ∧ (∀ i v, 0 ≤ y i v) ∧
    (∀ x ∈ A, B ≤ ((dest x).card : ℝ)) ∧
    Set.InjOn (fun p : (Σ _x : Ω, D) => move p.1 p.2) ↑(A.sigma dest) ∧
    (∀ x ∈ A, ∀ d ∈ dest x, F x - F (move x d) ≤ C +
      ∑ i, Real.log (1 + y i (label (move x d) i))) ∧
    Real.exp (C + K * ∑ i, ∑ v, y i v) < B * K^q

/-- Exponential generating series for residual degrees, with a shift for derivatives. -/
def series (k : ℕ) (z : ℝ) : ℝ := ∑' n : ℕ, z^n / ((Nat.factorial n : ℝ) * Nat.factorial (n+k))
/-- Mean degree at a given positive parameter. -/
def degreeMean (z : ℝ) : ℝ := z * series 1 z / series 0 z
/-- Logarithmic contribution per residual edge before minimization in z. -/
def rate (θ z : ℝ) : ℝ :=
  3 * Real.log θ - 3 + 2 * Real.log 2 + 2 / θ * Real.log (series 0 z) - 2 * Real.log z
/-- Degree multiplier evaluated at a positive solution of the stationary equation. -/
def multiplier (z : ℝ) : ℝ := z / (2 * degreeMean z * Real.sqrt (degreeMean z))
/-- The first t ranks are live. The index i runs from zero through m-1. -/
def alive (t i : ℕ) : ℝ := if i < t then 1 else 0
/-- Signed test of two disjoint rank exchanges at time t. -/
def swapTest (t i j k l : ℕ) : ℝ := (alive t i - alive t j) * (alive t k - alive t l)
/-- Covariance of one live indicator at two times under a uniform rank. -/
def covariance (m s t : ℕ) : ℝ := (min s t : ℕ) / (m : ℝ) - (s : ℝ) * t / (m : ℝ)^2
/-- Main term from a pair of adjacent edges in the drift. -/
def kernel (m t : ℕ) : ℝ := ∑ s ∈ Icc 1 m, covariance m s t ^ 2 / (s : ℝ)
/-- Truncated logarithmic gain, continued linearly at three quarters. -/
def gain (x : ℝ) : ℝ :=
  if x ≤ 3/4 then -Real.log (1-x) else -Real.log (1-3/4) + 4*(x-3/4)
/-- Slope at the point of expansion for the truncated logarithm. -/
def gainSlope (x : ℝ) : ℝ := 1 / (1 - min x (3/4))
/-- Smooth exponent for a list of per-step forbidden proportions. -/
def smooth {Ω : Type} (m : ℕ) (v : ℕ → Ω → ℝ) (x : Ω) : ℝ := ∑ t ∈ Icc 1 m, gain (v t x)
/-- Denominator for the first-order expansion at z. -/
def denominator (t : ℕ) (z : ℝ) : ℝ := t * (2 * (t : ℝ) - 1) * (1-z)
/-- Error budget for step t from its variance, pair, outer-pair and triple estimates.
The last term keeps the exact finite-size coefficient in the drift. -/
def stepError (m t : ℕ) (ℓ a W z V R S : ℝ) : ℝ :=
  16 * V + (|1-2*ℓ*(t/m)| * R + S) / denominator t z
  + |a * W * kernel m t * ((2*ℓ*(t/m)-1)/denominator t z - a/t)|

/-- A rank permutation moves only the selected ranks and their destinations. -/
def localized {I : Type} (U : Finset I) (σ : Equiv.Perm I) : Prop :=
  ∀ i, i ∉ U → (∀ j ∈ U, σ j ≠ i) → σ i = i
/-- Uniform per-rank bound obtained from the cost constant C. -/
def pinFactor (C : ℝ) (m : ℕ) : ℝ := (8 * Real.exp (8*C+3)) / m
/-- A deterministic sufficient condition for simultaneous prescribed-rank estimates.
For a small assignment the price of displacing its labels is charged to the new
order. The sets of available destinations may depend on the original order. -/
def displacementCost {I V : Type} [Fintype I] [Fintype V] (F : (I ≃ V) → ℝ)
    (C : ℝ) : Prop :=
  (∀ π, 0 ≤ F π ∧ F π ≤ C * Fintype.card I) ∧
  ∀ U : Finset I, U.Nonempty → 8*U.card ≤ Fintype.card I → ∀ a : I → V,
    ∃ (T : (I ≃ V) → Finset I) (y : I → V → ℝ),
      (∀ i v, 0 ≤ y i v) ∧
      pinFactor C (Fintype.card I) * (∑ i, ∑ v, y i v) ≤ U.card ∧
      ∀ π : I ≃ V, (∀ i ∈ U, π i = a i) →
        Fintype.card I ≤ 4*(T π).card ∧ Disjoint U (T π) ∧
        ∀ σ : Equiv.Perm I, localized U σ → (∀ i ∈ U, σ i ∈ T π) →
          F π - F (σ.symm.trans π) ≤ C * U.card +
            ∑ i, Real.log (1 + y i (π (σ.symm i)))

/-- Sites in the live set have ranks in T. -/
def livePinned {I V : Type} [Fintype I] [Fintype V]
    (T : Finset I) (J B : Finset V) (a : V → I) : Finset (I ≃ V) :=
  univ.filter fun π => (∀ v ∈ J, π.symm v = a v) ∧ (∀ v ∈ B, π.symm v ∈ T)

/-- A live rank has at least h live neighbours in the interaction graph H. -/
def star {I V : Type} [Fintype I] [Fintype V] (T : Finset I)
    (H : V → Finset V) (h : ℕ) : Finset (I ≃ V) :=
  univ.filter fun π => ∃ i ∈ T, h ≤ ((T.erase i).filter fun j => π j ∈ H (π i)).card

/-- An initial segment of the ranks for each possible remaining size. -/
def windows {I : Type} (m : ℕ) (R : ℕ → Finset I) : Prop :=
  (∀ t ≤ m, (R t).card = t) ∧ Monotone R
/-- Live sites of the order π at time t. -/
def sites {I V : Type} (R : ℕ → Finset I) (π : I ≃ V) (t : ℕ) : Finset V :=
  (R t).map π.toEmbedding
/-- Maximum live interaction degree, individual blocker costs, and the change
of the forbidden count on replacing one set of live sites by another. -/
def interactionModel {V : Type} [Fintype V] (D : ℕ) (H : V → Finset V)
    (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ) : Prop :=
  (∀ e, (H e).card ≤ D) ∧
  (∀ S, 0 ≤ Δ S ∧ Δ S ≤ S.card * (2 * (S.card : ℝ) - 1) ∧
    Δ S ≤ 2 * ∑ e ∈ S, ((H e ∩ S.erase e).card : ℝ) ∧
    (∀ e, 0 ≤ charge S e ∧ charge S e ≤ D) ∧ (∑ e ∈ Sᶜ, charge S e) ≤ Δ S) ∧
  ∀ S T, S.card = T.card → Δ S - Δ T ≤
    4 * ∑ e ∈ S \ T, ((H e ∩ S).card : ℝ) + ∑ e ∈ T \ S, charge S e

/-- Harmonic sum over the retained time steps. -/
def harmonicTail (m r : ℕ) : ℝ := ∑ t ∈ Ioc r m, 1 / (t : ℝ)
/-- The finite smallness conditions used in the relocation estimates. -/
def sparse (m r D : ℕ) : Prop := D ≤ m ∧ 16 * D * harmonicTail m r ≤ (m:ℝ) ∧
  16 * Real.exp 16 * D * harmonicTail m r * pinFactor 200 m ≤ 1
/-- Proportion of forbidden endpoint pairs. -/
def fraction {V : Type} (Δ : Finset V → ℝ) (S : Finset V) : ℝ :=
  Δ S / (S.card * (2 * (S.card : ℝ) - 1))
/-- The smooth exponent with a cutoff r. -/
def orderGain {I V : Type} (m r : ℕ) (R : ℕ → Finset I)
    (Δ : Finset V → ℝ) (π : I ≃ V) : ℝ :=
  ∑ t ∈ Ioc r m, gain (fraction Δ (sites R π t))

/-- Regular undirected interactions in the tilt by live adjacent pairs. -/
def pairModel {V : Type} (D : ℕ) (H : V → Finset V) : Prop :=
  (∀ i, (H i).card = D) ∧ (∀ i, i ∉ H i) ∧ (∀ i j, j ∈ H i ↔ i ∈ H j)
/-- Finite size and smallness hypotheses for the pair tilt. -/
def pairRegime (m D : ℕ) (a : ℝ) : Prop :=
  20 ≤ m ∧ 1 ≤ D ∧ 0 ≤ a ∧ 100 * a * D * harmonicTail m 0 ≤ 1
/-- The rank of the label i is in the initial segment of length t. -/
def present {V : Type} {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (i : V) : ℝ := alive t (π.symm i).val
/-- Centred live indicator at a site. -/
def centredSite {V : Type} {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (i : V) : ℝ :=
  present π t i - (t:ℝ)/m
/-- A statistic determined by the ranks assigned to the indicated labels. -/
def rankSupport {V : Type} {m : ℕ} (U : Finset V) (g : (Fin m ≃ V) → ℝ) : Prop :=
  ∀ π ρ, (∀ i ∈ U, π.symm i = ρ.symm i) → g π = g ρ
/-- Permute the labels assigned to the ranks. -/
def relabel {V : Type} (m : ℕ) (σ : Equiv.Perm V) : Equiv.Perm (Fin m ≃ V) :=
  Equiv.equivCongr (Equiv.refl _) σ.symm
/-- Harmonic contribution of a label summed over its live times. -/
def rankCost {V : Type} {m : ℕ} (π : Fin m ≃ V) (i : V) : ℝ := harmonicTail m (π.symm i).val
/-- The regular interaction indicator. -/
def tie {V : Type} (H : V → Finset V) (i j : V) : ℝ := if j ∈ H i then 1 else 0
/-- Signed number of interactions across the exchanged pairs. -/
def crossSign {V : Type} (H : V → Finset V) (e h f j : V) : ℝ :=
  tie H e f - tie H e j - tie H h f + tie H h j
/-- The sign test at one time for disjoint exchanges. -/
def signedTest {V : Type} {m : ℕ} (e h f j : V) (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (present π t e - present π t h) * (present π t f - present π t j)
/-- Unordered interaction pairs among the live labels. -/
def livePairs {V : Type} [Fintype V] {m : ℕ} (H : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (∑ i, present π t i * ∑ j ∈ H i, present π t j) / 2

/-- The exponent depending only on pairs at the different times. -/
def pairExponent {V : Type} [Fintype V] (m : ℕ) (H : V → Finset V)
    (a : ℝ) (π : Fin m ≃ V) : ℝ :=
  -a * ∑ t ∈ Ioc 0 m, livePairs H t π / t

/-- First bound on correlations of different sites outside a prescribed set. -/
def pairNoise (m D : ℕ) (a : ℝ) : ℝ := 1/(m:ℝ) + a + a^2 * (D:ℝ)^2
/-- Variance scale for the change of the pair exponent under a bounded permutation. -/
def pairVariance (m D : ℕ) (a : ℝ) : ℝ := a^2 * D * (1 + D * pairNoise m D a)
/-- External centred neighbour sum of a label whose rank may be moved. -/
def outsideSum {V : Type} {m : ℕ} (H : V → Finset V) (U : Finset V)
    (i : V) (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  ∑ j ∈ H i \ U, centredSite π t j

/-- Time-dependent variation bound before the harmonic weight. -/
def priceAt {V : Type} {m : ℕ} (H : V → Finset V) (U : Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (U.card:ℝ) + ∑ i ∈ U, |outsideSum H U i t π|

/-- An invariant bound on the change of the pair exponent when permuting U. -/
def oscillation {V : Type} {m : ℕ} (H : V → Finset V) (a : ℝ)
    (U : Finset V) (π : Fin m ≃ V) : ℝ :=
  2*a * ∑ t ∈ Ioc 0 m, ((∑ i ∈ U, present π t i) / t) * priceAt H U t π

/-- Explicit error scale for a local moment at time t under the pair tilt. -/
def pairError (m D t : ℕ) (a : ℝ) : ℝ :=
  10000000000000 * (pairVariance m D a * (1 + harmonicTail m t ^ 2) +
    harmonicTail m 0 / t)

/-- Each neighbour set splits into opposite endpoint classes. A label on one
side is adjacent to at most one label on the opposite side. -/
def pairSplit {V : Type} (ℓ : ℕ) (H L R : V → Finset V) : Prop :=
  pairModel (2*ℓ) H ∧ ∀ u, (L u).card = ℓ ∧ (R u).card = ℓ ∧
    Disjoint (L u) (R u) ∧ H u = L u ∪ R u ∧
    ∀ i ∈ L u, (∑ j ∈ R u, tie H i j) ≤ 1

/-- The adjacent pairs and the blocked triples at time t. -/
def obstruction {V : Type} [Fintype V] {m : ℕ} (H L R : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  livePairs H t π + ∑ u, (1-present π t u) *
    (∑ i ∈ L u, present π t i) * ∑ j ∈ R u, present π t j

/-- The fraction of forbidden pairs at one time. -/
def obstructionRatio {V : Type} [Fintype V] {m : ℕ} (H L R : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  obstruction H L R t π / (t * (2*(t:ℝ)-1))

/-- Adjacent pairs of centred indicators. -/
def pairComponent {V : Type} [Fintype V] {m : ℕ} (H : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (∑ u, ∑ i ∈ H u, centredSite π t u * centredSite π t i) / 2

/-- Pairs at opposite ends of a middle label. -/
def outerComponent {V : Type} [Fintype V] {m : ℕ} (L R : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  ∑ u, ∑ i ∈ L u, ∑ j ∈ R u, centredSite π t i * centredSite π t j

/-- Products involving both ends and the middle label. -/
def tripleComponent {V : Type} [Fintype V] {m : ℕ} (L R : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  ∑ u, ∑ i ∈ L u, ∑ j ∈ R u, centredSite π t i * centredSite π t j * centredSite π t u

/-- Analytic bound on the error sum for the pair tilt. -/
def pairBudget (m ℓ : ℕ) : ℝ :=
  10000000000000 * (3*m*pairVariance m (2*ℓ) ((ℓ:ℝ)/m) + harmonicTail m 0 ^ 2)
/-- Integrated leading term less the finite errors in the pair comparison. -/
def pairCorrection (m ℓ : ℕ) : ℝ := (ℓ:ℝ)^3/m * (1-1/(m:ℝ)^2)/24 -
    (ℓ:ℝ)^2/m * (16+44*pairBudget m ℓ)
/-- Explicit loss in the exponential comparison after deterministic cancellation. -/
def bulkError (n d m : ℕ) : ℝ :=
  let x := (d:ℝ)/n
  let σ := (d:ℝ)^3/(n:ℝ)^2
  1000000000000000000 * (x*(1+harmonicTail m 0 ^ 2)+σ*(1+σ))

/-- Product Bernoulli law on subsets of an index set. -/
def bern {V : Type} (p : ℝ) (I : Finset V) (g : Finset V → ℝ) : ℝ :=
  ∑ S ∈ I.powerset, (p^S.card * (1-p)^(I.card-S.card)) * g S
/-- Centred coordinate of a subset. -/
def bit {V : Type} [DecidableEq V] (p : ℝ) (S : Finset V) (i : V) : ℝ :=
  (if i ∈ S then 1 else 0) - p
/-- Entrywise and row and column bounds on a nonnegative matrix. -/
def boundedMatrix {V : Type} [Fintype V] (M : V → V → ℝ) (A D : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ D ∧ (∀ i j, 0 ≤ M i j ∧ M i j ≤ A) ∧
    (∀ i, (∑ j, M i j) ≤ D) ∧ (∀ j, (∑ i, M i j) ≤ D)

/-- Truncation event for all absolute centred row sums. -/
def tame {V : Type} [DecidableEq V] (M : V → V → ℝ)
    (p K : ℝ) (I S : Finset V) : Prop :=
  ∀ i, (∑ j ∈ I, M i j * |bit p S j|) ≤ K

/-- Smallness conditions for the exponential moment estimate. -/
def quadRegime (A D K p b : ℝ) : Prop := 0 ≤ K ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
    |b| * K ≤ 1/1000 ∧ |b| * p*D ≤ 1/1000 ∧ b^2*p*A*D ≤ 1/1000
/-- Off-diagonal quadratic form in centred subset coordinates. -/
def quadForm {V : Type} [DecidableEq V] (B : V → V → ℝ)
    (p : ℝ) (I S : Finset V) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else B i j * bit p S i * bit p S j

/-- A quadratic product of outer sites gated by an absent middle site. -/
def outerForm {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → V → ℝ) (p : ℝ) (S : Finset V) : ℝ :=
  ∑ g, ∑ i, ∑ j, if g ∈ S then 0 else W g i j * bit p S i * bit p S j

/-- Admissible triples of distinct sites with bounded outer-pair multiplicity. -/
def outerMatrix {V : Type} [Fintype V] (M : V → V → ℝ)
    (W : V → V → V → ℝ) : Prop :=
  (∀ g i j, W g i j ≠ 0 → g ≠ i ∧ g ≠ j ∧ i ≠ j) ∧
    ∀ i j, (∑ g, |W g i j|) ≤ M i j

/-- The pair exponent built from centred indicators at every time. -/
def rawPairs {V : Type} [Fintype V] (m : ℕ) (H : V → Finset V)
    (a : ℝ) (π : Fin m ≃ V) : ℝ :=
  -a * ∑ t ∈ Ioc 0 m, pairComponent H t π / t

/-- Ranks of the first t edges in the reverse order. -/
def block (m t : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < t
/-- Uniform subsets as the time marginals of an order. -/
def liveUniform (m : ℕ) (V : Type) [Fintype V] : Prop :=
  ∀ t ≤ m, ∀ g : Finset V → ℝ,
    (∑ π : Fin m ≃ V, g (sites (block m) π t)) / Fintype.card (Fin m ≃ V) =
      (∑ S ∈ powersetCard t univ, g S) / (m.choose t : ℝ)

/-- Contact graph controlling the multiplicity of the middle edge. -/
def contactModel {V : Type} [Fintype V] (D : ℕ) (J L R : V → Finset V) : Prop :=
  (∀ i, (J i).card ≤ D) ∧ (∀ i j, j ∈ J i ↔ i ∈ J j) ∧
    ∀ i j, (univ.filter (fun g => i ∈ L g ∧ j ∈ R g)).card ≤
      if j ∈ J i then 4 else 0

/-- Opposite endpoints of an absent middle edge, with the outside labels centred. -/
def gated {V : Type} [Fintype V] {m : ℕ} (L R : V → Finset V)
    (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  (1-(t:ℝ)/m) * outerComponent L R t π - tripleComponent L R t π

/-- Probability bound for prescribed ranks under a smooth change of measure. -/
def pinned {V : Type} [Fintype V] {m : ℕ} (F : (Fin m ≃ V) → ℝ) : Prop :=
  ∀ (U : Finset (Fin m)) (a : Fin m → V),
    (∑ π ∈ assigned (fun σ : Fin m ≃ V => σ) U a, tilted F 1 π) ≤
      pinFactor 200 m ^ U.card

/-- Upper bound for the number of live neighbours at time t. -/
def loadCap (m D t : ℕ) : ℝ := 4*(D:ℝ)*t*pinFactor 200 m + 16 * Real.log (m+1:ℝ)
/-- Uniform live-neighbour bound over all vertices and positive times. -/
def capped {V : Type} {m : ℕ} (D : ℕ) (H : V → Finset V) (π : Fin m ≃ V) : Prop :=
  ∀ t ∈ Ioc 0 m, ∀ i, ((H i ∩ sites (block m) π t).card : ℝ) ≤ loadCap m D t
/-- No two distinct sites in the first h positions interact. -/
def separated {V : Type} {m : ℕ} (h : ℕ) (J : V → Finset V) (π : Fin m ≃ V) : Prop :=
  ∀ i ∈ sites (block m) π h, ∀ j ∈ J i, j ∈ sites (block m) π h → i = j
/-- The event on which the pointwise upper estimate is applied. -/
def controlled {V : Type} {m : ℕ} (ℓ D h : ℕ) (H J : V → Finset V) (π : Fin m ≃ V) : Prop :=
  capped (2*ℓ) H π ∧ capped D J π ∧ separated h J π
/-- Cost of the exceptional orders. -/
def exceptional (m D h : ℕ) : ℝ := 2*(m:ℝ)^2/(m+1:ℝ)^8 + (m:ℝ)*D*(h*pinFactor 200 m)^2
/-- Centred row bound for a contact matrix of degree at most D. -/
def absLoad (m D t : ℕ) : ℝ := loadCap m D t + (D:ℝ)*((t:ℝ)/m)
/-- Smallness and exponential costs for a single time after decoupling. -/
def momentRegime (m ℓ D t : ℕ) (x y E : ℝ) : Prop :=
  let p := (t:ℝ)/m
  quadRegime 1 (2*ℓ) (absLoad m (2*ℓ) t) p (2*x) ∧
  quadRegime 4 (4*D) (4*absLoad m D t) p (16*y) ∧
  256*(2*x)^2*p^2*1*(2*ℓ)*m ≤ E ∧
  256*(16*y)^2*p^2*4*(4*D)*m ≤ E

/-- Combinatorial hypotheses and the deterministic reference curve of the smooth law. -/
structure smoothData {V : Type} [Fintype V] (m ℓ D : ℕ) (ρ : ℝ)
    (H J L R : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (z : ℕ → ℝ) : Prop where
  uniform : liveUniform m V
  pairs : pairSplit ℓ H L R
  contacts : contactModel D J L R
  interaction : interactionModel D J Δ charge
  count : ∀ t ∈ Ioc 0 m, ∀ π : Fin m ≃ V,
    Δ (sites (block m) π t) = obstruction H L R t π
  positive : 0 ≤ ρ
  curve : ∀ t ∈ Ioc 0 m, 0 ≤ z t ∧ z t ≤ 3/4 ∧
    |(m*ℓ*((t:ℝ)/m)^2 + m*(1-(t:ℝ)/m)*(ℓ:ℝ)^2*((t:ℝ)/m)^2)/(t*(2*(t:ℝ)-1)) - z t| ≤
      9*ρ/t

/-- Incident-pair coefficient remaining after removal of a fraction q of the pair exponent. -/
def residualCoeff (m ℓ D t : ℕ) (q : ℝ) : ℝ := 4 + (8*loadCap m D t + (1-q)*t)*((ℓ:ℝ)/m)
/-- Common scale of the single time exponential parameters at mixing weight u. -/
def timeScale (m r t : ℕ) (u : ℝ) : ℝ := harmonicTail m r / ((1-u)*t)
/-- Numerical smallness conditions for the smooth upper bound. The exponent starts after
rank k. The matrix estimates start after rank r. -/
structure smoothRegime (m ℓ D k r h : ℕ) (c u E : ℝ) : Prop where
  start : k ≤ r
  tail : r < m
  degree : ℓ ≤ m
  early : h = r ∨ (h = 0 ∧ u = 0)
  mix : u ∈ Set.Ico (0:ℝ) 1
  tilt : c ∈ Set.Icc (0:ℝ) 2
  fraction : u*c ≤ 1
  cost : exceptional m D h < 1
  pair : pairRegime m (2*ℓ) (c*((ℓ:ℝ)/m))
  pins : sparse m k D
  moment : ∀ t ∈ Ioc r m, momentRegime m ℓ D t
    (timeScale m r t u * residualCoeff m ℓ D t (u*c))
    (timeScale m r t u * 4) E

/-- Finite upper correction for the smooth exponent relative to the reference curve. -/
def smoothCorrection (m ℓ D k r h : ℕ) (ρ c u E : ℝ) : ℝ :=
  36*ρ*harmonicTail m 0 + 4*((r-k-h:ℕ):ℝ) +
    u*(c^2*((ℓ:ℝ)^3/m)*(1-1/(m:ℝ)^2)/24 + 32*((ℓ:ℝ)^2/m)*pairBudget m ℓ) +
    (1-u)*(Real.log (4*((m:ℝ)+1)) + E) - Real.log (1-exceptional m D h)

/-- The fraction of forbidden pairs along a fixed order. -/
def level {V : Type} {m : ℕ} (Δ : Finset V → ℝ) (π : Fin m ≃ V) (t : ℕ) : ℝ :=
  fraction Δ (sites (block m) π t)
/-- The logarithmic gain at one time. -/
def stepLog {V : Type} {m : ℕ} (Δ : Finset V → ℝ) (π : Fin m ≃ V) (t : ℕ) : ℝ :=
  -Real.log (1-level Δ π t)
/-- Every step with more than q edges left has logarithmic gain at most L. -/
def moderate {V : Type} {m : ℕ} (Δ : Finset V → ℝ) (q : ℕ) (L : ℝ) (π : Fin m ≃ V) : Prop :=
  ∀ t ∈ Ioc q m, stepLog Δ π t ≤ L
/-- Truncated weight of the steps preceding a prescribed terminal set. -/
def exteriorWeight {V : Type} {m : ℕ} (Δ : Finset V → ℝ) (q : ℕ) (L : ℝ) (π : Fin m ≃ V) : ℝ :=
  if moderate Δ q L π then Real.exp (∑ t ∈ Ioc q m, stepLog Δ π t) else 0
/-- Terminal comparisons on subsets of the site space. -/
structure terminalModel {V : Type} [Fintype V] (D : ℕ) (H : V → Finset V)
    (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ) : Prop where
  model : interactionModel D H Δ charge
  eligible : ∀ S, (S.card:ℝ) ≤ S.card*(2*(S.card:ℝ)-1)-Δ S
  inside : ∀ S T I, I ⊆ S → S \ I ⊆ T → Δ S - Δ T ≤ I.card*(2*(I.card:ℝ)-1) +
    4*(∑ e ∈ I, ((H e ∩ T).card:ℝ)) + ∑ i ∈ T \ S, charge S i

/-- Uniform bound for the chance that the forbidden fraction exceeds α at time t. -/
def levelCost (m D t : ℕ) (α : ℝ) : ℝ := t * (2:ℝ)^t * (m * pinFactor 200 m) *
    (D * pinFactor 200 m)^⌈α*((t:ℝ)-1)⌉₊
/-- Moment cost of the number of times with high forbidden fraction. -/
def visitCost (m D : ℕ) (L α : ℝ) : ℝ := 1 + ∑ t ∈ Ioc 1 m, Real.exp (2*L*t)*levelCost m D t α
/-- Weight of all orders without an almost blocked step after rank j. -/
def shortCost (m D k j : ℕ) (L α : ℝ) : ℝ := Real.exp (L*k) * Real.sqrt (visitCost m D L α) *
    (1 + ∑ t ∈ Ioc 1 j, (2*(t:ℝ))^t * Real.sqrt (levelCost m D t (1/2)))
/-- The singular product coming from the pairs inside the forced set. -/
def innerProduct (m q : ℕ) : ℝ := ∏ t ∈ Ioc q m, (1-((q:ℝ)/t)^2)⁻¹
/-- The numerical conditions for displacing terminal edges. -/
structure moveRegime (m D k q : ℕ) (L α γ δ τ : ℝ) : Prop where
  start : 0 < q
  stop : q ≤ m
  tail : sparse m k D
  large : 1 ≤ L
  alpha : α ∈ Set.Ioc (0:ℝ) (1/2)
  gamma : γ ∈ Set.Ioc (0:ℝ) 1
  cheap : 0 < δ
  loss : τ ∈ Set.Ico (0:ℝ) 1
  choice : 2*q*δ + 2*D*harmonicTail m k ≤ m*τ*δ

/-- Cost of applying the logarithm to a perturbed product of two probabilities. -/
def secantCost (L γ : ℝ) : ℝ := 8*(1+L)/γ
/-- Uniform bound for the exterior weight of a single assignment, relative to
the smooth partition. -/
def moveCost (m D k q : ℕ) (L α γ δ τ : ℝ) : ℝ :=
  let g := secantCost L γ
  innerProduct m q * visitCost m D L α *
    Real.exp (L*(k+γ*q)+g*q*(α+δ)+
      8*g*Real.exp (8*g)*pinFactor 200 m*D*harmonicTail m k*q) /
    (m*(1-τ))^q

/-- Logarithmic scale for the time horizon. -/
def sizeScale (n : ℕ) : ℝ := 8*(1+Real.log n)
/-- Logarithmic scale for the inverse density. -/
def sparsityScale (n d : ℕ) : ℝ := 8*(1+Real.log ((n:ℝ)/d))
/-- Smooth cutoff ensuring a short harmonic tail. -/
def initialCut (n d m : ℕ) : ℕ := ⌊m*((d:ℝ)/n)^6⌋₊
/-- Cutoff between the small-time and generating function estimates. -/
def terminalCut (n : ℕ) : ℕ := ⌈sizeScale n ^ 2⌉₊
/-- Finite inequalities on the scales used to apply the pointwise estimates. -/
structure pointData (n d m k j : ℕ) (s y b : ℝ) : Prop where
  positive : 1 ≤ d
  half : 2*d ≤ n
  shape : n*d = 2*m
  cut : k = initialCut n d m
  split : j = terminalCut n
  upper : b = sizeScale n
  lower : y = sparsityScale n d
  ratio : Real.exp s = y
  large : 1000000 ≤ s
  slow : s^100 ≤ y
  horizon : b^100 ≤ (m:ℝ)
  vertices : b^100 ≤ (n:ℝ)

/-- Deterministic grid error for the regular enumeration expression. -/
def gridError (n d m : ℕ) : ℝ :=
  let ρ := (d:ℝ)/(n-1:ℝ)
  200*ρ*(1+harmonicTail m 0)+10*d*ρ^2

/-- Choice of generating parameter on the vertices outside a concentrating neighbourhood. -/
def outerParameter (n d : ℕ) (z : ℝ) : ℝ := z*((d:ℝ)/n)^4
/-- Optimized logarithmic gain for fixed average residual degree. -/
def profile (θ : ℝ) : ℝ := sInf (rate θ '' Set.Ioi 0)
/-- Exponent per target degree for a specified residual degree. -/
def objective (c θ : ℝ) : ℝ := θ/2 * (2*Real.log c + profile θ)
/-- Extreme exponent at the square-root degree scale. -/
def extremeRate (c : ℝ) : ℝ := sSup (objective c '' Set.Ioi 0)
/-- A cutoff beyond which the quadratic choice has negative exponent. -/
def degreeCut (c : ℝ) : ℝ := Real.exp (2*Real.log c + 2 + 2*Real.log 2)
/-- Error in the logarithmic degree ratio including the terminal comparison. -/
def sizeError (n d : ℕ) (s c : ℝ) : ℝ := |Real.log ((d:ℝ)^2/n)-2*Real.log c|+100/s
/-- Relatively scaled large-degree exponent. -/
def largeRate (n d : ℕ) : ℝ := (d:ℝ)^3/n
/-- Weight of a degree vector at activity z. -/
def degreeMass {V : Type} [Fintype V] (z : ℝ) (j : V → ℕ) : ℝ :=
  z^(∑ v, j v) / (∏ v, ((j v).factorial:ℝ))^2
/-- Simultaneous error bound for the degree sum and its quadratic and cubic moments. -/
def degreeEnergy {V : Type} [Fintype V] (z : ℝ) (d : ℕ) (j : V → ℕ) : ℝ :=
  (((∑ v, j v):ℝ) - d*degreeMean z)^2 + ((∑ v, (j v:ℝ)^2) - d*z)^2 +
    ∑ v, (j v:ℝ)^3

end RankTilt
-- END SHARED DEFINITIONS

open RankTilt
open scoped Classical

namespace RankTiltChallenge

theorem product {V I : Type} [Fintype V] (s : Finset I) (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by sorry

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by sorry

theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by sorry

theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by sorry

theorem centered (p x y z : ℝ) : (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by sorry

theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D) (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by sorry

theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by sorry

theorem rankMoment {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ (U : Finset I) (a : I → V), (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i, (1 + y i (label x i))) ≤ Real.exp (K * ∑ i, ∑ v, y i v) := by sorry

theorem assignmentBound {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    [Nonempty Ω] [Nonempty V] (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ) (hk : 0 < K)
    (h : ∀ (U : Finset I), U.Nonempty → ∀ a : I → V,
      exchanges D label F K (assigned label U a) U.card)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card := by sorry

theorem centeredTests {I : Type} [Fintype I] (X : I → ℝ) (p : ℝ)
    (h : ∑ i, X i = (Fintype.card I : ℝ) * p) (e f : I) (z : ℝ) :
    (∑ i, ∑ j, (X e-X i)*(X f-X j)*z) = (Fintype.card I : ℝ)^2 * (X e-p)*(X f-p)*z := by sorry

theorem exponentialError (x y : ℝ) : |Real.exp y - Real.exp x - (y-x)*Real.exp x| ≤
      (y-x)^2 * (Real.exp y + Real.exp x) := by sorry

theorem mixedEstimate {Ω : Type} [Fintype Ω] [Nonempty Ω] (σ τ : Equiv.Perm Ω)
    (F B R : Ω → ℝ) (b : ℝ) (hs : ∀ x, B (σ x) = -B x) (ht : ∀ x, B (τ x) = -B x)
    (hr : ∀ x, R (σ x) = R x ∧ R (τ x) = R x)
    (h : ∀ x, |F (σ x) - F x| ≤ R x ∧ |F (τ x) - F x| ≤ R x ∧ |F (σ (τ x)) - F x| ≤ R x) :
    |4 * mean F b B - b * mean F b (fun x => B x * mixed σ τ F x)| ≤
      6*b^2 * mean F b (fun x => |B x| * R x ^ 2) := by sorry

theorem integrateDrift {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (L V ε : ℝ)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) 1, |mean F b F - (L+b*V)| ≤ ε) :
    |Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) - (L + V/2)| ≤ ε := by sorry

theorem seriesDerivative (k : ℕ) (z : ℝ) : HasDerivAt (series k) (series (k+1) z) z := by sorry

theorem seriesBounds (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ series 0 z ∧ Real.log (series 0 z) ≤ min z (2 * Real.sqrt z) := by sorry

theorem degreeMeanBounds (z : ℝ) (hz : 0 < z) :
    0 < degreeMean z ∧ degreeMean z ^ 2 < z ∧ z ≤ degreeMean z * (degreeMean z + 1) := by sorry

theorem criticalPoint :
    ∃! z : ℝ, 0 < z ∧ 3 * degreeMean z = 2 * Real.log (series 0 z) := by sorry

theorem variational (u : ℝ) (hu : 0 < u) (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 < multiplier u ∧
    (∀ θ : ℝ, 0 < θ → ∃ z : ℝ, 0 < z ∧ rate θ z ≤ -2 * Real.log (multiplier u)) ∧
    (∀ z : ℝ, 0 < z → -2 * Real.log (multiplier u) ≤ rate (degreeMean u) z) := by sorry

theorem subcritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    c < multiplier u ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, 0 < θ →
      ∃ z : ℝ, 0 < z ∧ 2 * Real.log c + rate θ z ≤ -ε := by sorry

theorem supercritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    multiplier u < c ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 < z →
      ε ≤ 2 * Real.log c + rate θ z := by sorry

theorem independentRanks (m s t : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) (ht : t ≤ m) :
    (∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, ∑ l ∈ range m,
      swapTest s i j k l * swapTest t i j k l) =
    4 * (m : ℝ)^4 * covariance m s t ^ 2 := by sorry

theorem kernelSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)) = (1-1/(m : ℝ)^2)/12 := by sorry

theorem kernelRemainder (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)^2) ≤ 2 / (m : ℝ) := by sorry

theorem gainBounds (x : ℝ) (h : 0 ≤ x) (hx : x < 1) :
    0 ≤ gain x ∧ gain x ≤ -Real.log (1-x) ∧ gain x ≤ 4*x := by sorry

theorem gainRemainder (x z : ℝ) : 0 ≤ gain x - gain z - gainSlope z * (x-z) ∧
      gain x - gain z - gainSlope z * (x-z) ≤ 16 * (x-z)^2 := by sorry

theorem gainMixed (x y z w R : ℝ) (hx : 0 ≤ x)
    (hy : |y-x| ≤ R) (hz : |z-x| ≤ R) (hw : |w-x| ≤ R) :
    |gain x - gain y - gain z + gain w - (x-y-z+w)| ≤ 4*x*|x-y-z+w| + 48*R^2 := by sorry

theorem normalizer {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (m : ℕ) (hm : 1 ≤ m) (ℓ a W : ℝ) (v P Q C : ℕ → Ω → ℝ) (z V R S : ℕ → ℝ)
    (hz : ∀ t ∈ Icc 1 m, z t ≤ 3/4)
    (hdelta : ∀ t ∈ Icc 1 m, ∀ x, t * (2 * (t : ℝ) - 1) * (v t x - z t) =
      (1-2*ℓ*(t/m))*P t x + (1-(t : ℝ)/m)*Q t x - C t x)
    (hvar : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      mean (smooth m v) b (fun x => (v t x - z t)^2) ≤ V t)
    (hpair : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      |mean (smooth m v) b (P t) + b*a*W*kernel m t| ≤ R t)
    (hrest : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      |mean (smooth m v) b (Q t)| + |mean (smooth m v) b (C t)| ≤ S t) :
    |Real.log ((∑ x, Real.exp (smooth m v x)) / (Fintype.card Ω : ℝ))
      - ((∑ t ∈ Icc 1 m, gain (z t)) + a^2 * W * (1-1/(m : ℝ)^2)/24)| ≤
      ∑ t ∈ Icc 1 m, stepError m t ℓ a W (z t) (V t) (R t) (S t) := by sorry

theorem pinBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    [Nonempty (I ≃ V)] (F : (I ≃ V) → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hd : displacementCost F C) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (U : Finset I) (a : I → V) : (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted F b π) ≤
      pinFactor C (Fintype.card I) ^ U.card := by sorry

theorem liveBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hk : 0 ≤ K) (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (J B : Finset V) (a : V → I) (hj : Disjoint J B) :
    (∑ π ∈ livePinned T J B a, w π) ≤ K^J.card * (T.card * K)^B.card := by sorry

theorem starBound {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hw : ∀ π, 0 ≤ w π) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (H : V → Finset V) (D k : ℕ) (hD : ∀ v, (H v).card ≤ D) :
    (∑ π ∈ star T H k, w π) ≤
      T.card * (2:ℝ)^T.card * (Fintype.card V * K) * (D*K)^k := by sorry

theorem displacementEstimate {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D) :
    displacementCost (orderGain m r R Δ) 200 := by sorry

theorem prescribedRanks {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted (orderGain m r R Δ) b π) ≤
      pinFactor 200 m ^ U.card := by sorry

theorem highDeficit {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (t k : ℕ) (ht : t ≤ m) :
    (∑ π ∈ univ.filter (fun π : I ≃ V => 2*(t:ℝ)*k < Δ (sites R π t)),
        tilted (orderGain m r R Δ) b π) ≤
      t * (2:ℝ)^t * (m * pinFactor 200 m) * (D * pinFactor 200 m)^k := by sorry

theorem rankCosts {V : Type} [Fintype V] {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (ht : t ≤ m) :
    (∑ i, rankCost π i) = m ∧ (∑ i, rankCost π i ^ 2) ≤ 2 * (m:ℝ) ∧
    (∑ i, present π t i * rankCost π i ^ 2) ≤
      4 * (t:ℝ) * (1 + harmonicTail m t ^ 2) := by sorry

theorem pairOscillation {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      2*a*D * ∑ i ∈ U, rankCost π i := by sorry

theorem pairExchange {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ} {H : V → Finset V}
    (h : pairModel D H) (a : ℝ) (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j)
    (h₃ : e ≠ f) (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) (π : Fin m ≃ V) :
    mixed (relabel m (Equiv.swap e i)) (relabel m (Equiv.swap f j)) (pairExponent m H a) π =
      -a * crossSign H e i f j * ∑ t ∈ Ioc 0 m, signedTest e i f j t π / t := by sorry

theorem exteriorCost {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (i : V) (hi : i ∉ U) (f : Fin m → ℝ) (hf : ∀ r, 0 ≤ f r) :
    mean (pairExponent m H a) b (fun π => g π * f (π.symm i)) ≤
      6 * ((∑ r, f r)/(m:ℝ)) * mean (pairExponent m H a) b g := by sorry

theorem localComparison {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) :
    |mean (pairExponent m H a) b g - mean (pairExponent m H a) 0 g| ≤
      100 * a * D * mean (pairExponent m H a) b
        (fun π => |g π| * (1 + ∑ i ∈ U, rankCost π i)) := by sorry

theorem pairCorrelation {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (t : ℕ) (ht : t ≤ m) (e f : V) (he : e ∉ U) (hf : f ∉ U) (hne : e ≠ f) :
    let F := pairExponent m H a
    |mean F b (fun π => g π * (centredSite π t e * centredSite π t f))| ≤
      2000 * pairNoise m D a * mean F b g := by sorry

theorem pairSensitivity {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    oscillation H a U (relabel m σ π) = oscillation H a U π ∧
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      oscillation H a U π := by sorry

theorem pairSensitivityMoment {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) :
    let F := pairExponent m H a
    mean F b (fun π => g π * oscillation H a U π ^ 2) ≤ 3000000 * pairVariance m D a *
        mean F b (fun π => g π * ∑ i ∈ U, rankCost π i ^ 2) := by sorry

theorem uniformKernel {V : Type} [Fintype V] {m : ℕ} [Nonempty (Fin m ≃ V)]
    (F : (Fin m ≃ V) → ℝ) (hm : 0 < m) (s t : ℕ) (hs : s ≤ m) (ht : t ≤ m)
    (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j) (h₃ : e ≠ f)
    (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) :
    |mean F 0 (fun π => signedTest e i f j t π * signedTest e i f j s π) -
      4 * covariance m s t ^ 2| ≤ 100 * ((t:ℝ)/m) / m := by sorry

theorem pairDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m) (e f : V) (hne : e ≠ f) :
    |mean (pairExponent m H a) b (fun π => centredSite π t e * centredSite π t f) +
      b*a*tie H e f*kernel m t| ≤ ((t:ℝ)/m)^2 * pairError m D t a := by sorry

theorem tripleDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m)
    (e f g : V) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) : |mean (pairExponent m H a) b
      (fun π => centredSite π t e * centredSite π t f * centredSite π t g)| ≤
        ((t:ℝ)/m)^3 * pairError m D t a := by sorry

theorem obstructionExpansion {V : Type} [Fintype V] {m ℓ t : ℕ} {H L R : V → Finset V}
    (h : pairSplit ℓ H L R) (hm : 0 < m) (ht : t ≤ m) (π : Fin m ≃ V) :
    let p := (t:ℝ)/m
    obstruction H L R t π = m*ℓ*p^2 + m*(1-p)*(ℓ:ℝ)^2*p^2 + (1-2*ℓ*p)*pairComponent H t π +
        (1-p)*outerComponent L R t π - tripleComponent L R t π := by sorry

theorem pairErrorSum (m ℓ : ℕ) :
    (∑ t ∈ Ioc 0 m, pairError m (2*ℓ) t ((ℓ:ℝ)/m)) ≤ pairBudget m ℓ := by sorry

theorem pairLaw {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H L R : V → Finset V} (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (z : ℕ → ℝ) (hz : ∀ t ∈ Ioc 0 m, z t ≤ 3/4 ∧
      mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z t)
    (hv : ∀ t ∈ Ioc 0 m, ∀ π : Fin m ≃ V, obstructionRatio H L R t π < 1) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + pairCorrection m ℓ ≤
      Real.log ((∑ π : Fin m ≃ V, Real.exp
        (∑ t ∈ Ioc 0 m, -Real.log (1-obstructionRatio H L R t π))) /
          Fintype.card (Fin m ≃ V)) := by sorry

theorem pairCorrectionBound (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    (d:ℝ)^2/(12*n) + 200*ρ*(1+harmonicTail m 0) + 10*d*ρ^2 ≤
      pairCorrection m (d-1) + bulkError n d m := by sorry

open Filter Topology in
theorem bulkAtScale (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k) (C : ℝ)
    (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C) : (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧ ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      bulkError (n k) (d k) (m k) ≤
        1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε := by sorry

open Filter Topology in
theorem bulkLimit (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (hs : Tendsto (fun k => (d k:ℝ)^3/(n k:ℝ)^2) atTop (𝓝 0)) : (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧
    Tendsto (fun k => bulkError (n k) (d k) (m k)) atTop (𝓝 0) := by sorry

theorem bernLinear {V : Type} [DecidableEq V] {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset V) (a : V → ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1) :
    bern p I (fun S => Real.exp (∑ i ∈ I, a i * bit p S i)) ≤
      Real.exp (2*p * ∑ i ∈ I, a i^2) := by sorry

theorem quadraticBound {V : Type} [Fintype V] [DecidableEq V]
    {M B : V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hb : ∀ i j, |B i j| ≤ M i j) (hr : quadRegime A D K p b) (I : Finset V) :
    bern p I (fun S => if tame M p K I S then Real.exp (b * quadForm B p I S) else 0) ≤
      Real.exp (256*b^2*p^2*A*D*Fintype.card V) := by sorry

theorem outerBound {V : Type} [Fintype V] [DecidableEq V]
    {M : V → V → ℝ} {W : V → V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hw : outerMatrix M W) (hr : quadRegime A D K p (8*b)) :
    bern p univ (fun S => if tame M p K univ S then Real.exp (b * outerForm W p S) else 0) ≤
      Real.exp (256*(8*b)^2*p^2*A*D*Fintype.card V) := by sorry

theorem subsetConditioning {V : Type} [Fintype V] {m t : ℕ} (hm : 0 < m)
    (hc : Fintype.card V = m) (ht : t ≤ m) (g : Finset V → ℝ) (hg : ∀ S, 0 ≤ g S) :
    (∑ S ∈ powersetCard t univ, g S) / (m.choose t : ℝ) ≤
      (m+1:ℝ) * bern ((t:ℝ)/m) univ g := by sorry
theorem rawPairMoment {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {c : ℝ} (h : pairModel (2*ℓ) H)
    (hc : c ∈ Set.Icc (0:ℝ) 2) (hr : pairRegime m (2*ℓ) (c*((ℓ:ℝ)/m))) :
    |Real.log ((∑ π : Fin m ≃ V, Real.exp (rawPairs m H (c*((ℓ:ℝ)/m)) π)) /
        Fintype.card (Fin m ≃ V)) - c^2 * ((ℓ:ℝ)^3/m) * (1-1/(m:ℝ)^2)/24| ≤
        32 * ((ℓ:ℝ)^2/m) * pairBudget m ℓ := by sorry

theorem weightedTransfer {Ω J : Type} [Fintype Ω] [Nonempty Ω]
    (F D : Ω → ℝ) (T : Finset J) (R : J → Ω → ℝ) (W : Ω → Prop)
    (u : ℝ) (w : J → ℝ) (A B L δ : ℝ) (hu : 0 ≤ u) (hw : ∀ j ∈ T, 0 ≤ w j)
    (hs : u + ∑ j ∈ T, w j = 1) (hδ : δ < 1)
    (hW : 1 - δ ≤ mean F 1 (fun x => if W x then 1 else 0))
    (hD : mean F 0 (fun x => Real.exp (D x)) ≤ Real.exp A)
    (hR : ∀ j ∈ T, mean F 0 (fun x => if W x then Real.exp (R j x) else 0) ≤ Real.exp B)
    (hF : ∀ x, W x → F x ≤ L + u*D x + ∑ j ∈ T, w j * R j x) :
    Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) ≤
      L + u*A + (1-u)*B - Real.log (1-δ) := by sorry

theorem controlledMass {V : Type} [Fintype V] {m ℓ D h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J : V → Finset V} {F : (Fin m ≃ V) → ℝ} (hm : 0 < m) (hh : h ≤ m)
    (hH : pairModel (2*ℓ) H) (hJ : ∀ i, (J i).card ≤ D) (hf : pinned F) :
    1 - exceptional m D h ≤ mean F 1
      (fun π => if controlled ℓ D h H J π then 1 else 0) := by sorry

theorem oneMoment {V : Type} [Fintype V] {m ℓ D h t : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {x y E : ℝ} (hm : 0 < m) (ht : t ∈ Ioc 0 m)
    (hH : pairSplit ℓ H L R) (hJ : contactModel D J L R)
    (hu : liveUniform m V) (hr : momentRegime m ℓ D t x y E) (F : (Fin m ≃ V) → ℝ) :
    mean F 0 (fun π => if controlled ℓ D h H J π then
      Real.exp (x*|pairComponent H t π| + y*|gated L R t π|) else 0) ≤
        4*((m:ℝ)+1)*Real.exp E := by sorry

theorem smoothUpper {V : Type} [Fintype V] {m ℓ D k r h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {z : ℕ → ℝ} {ρ c u E : ℝ} (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hs : smoothRegime m ℓ D k r h c u E) :
    Real.log ((∑ π : Fin m ≃ V, Real.exp (orderGain m k (block m) Δ π)) /
        Fintype.card (Fin m ≃ V)) ≤
      (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + smoothCorrection m ℓ D k r h ρ c u E := by sorry

theorem truncatedPairLaw {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H L R : V → Finset V} (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (z : ℕ → ℝ) (hz : ∀ t ∈ Ioc 0 m, z t ≤ 3/4 ∧
      mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z t) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + pairCorrection m ℓ ≤
      Real.log ((∑ π : Fin m ≃ V, Real.exp
        (∑ t ∈ Ioc 0 m, gain (obstructionRatio H L R t π))) /
          Fintype.card (Fin m ≃ V)) := by sorry

theorem trimmedLower {Ω : Type} [Fintype Ω] [Nonempty Ω] {m k : ℕ} (hk : k ≤ m)
    (v : ℕ → Ω → ℝ) (z : ℕ → ℝ)
    (hz : ∀ t ∈ Ioc 0 m, 0 ≤ z t ∧ z t ≤ 3/4 ∧ mean (fun _ => 0) 0 (v t) = z t) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) - 4*k ≤
      Real.log ((∑ π, Real.exp (∑ t ∈ Ioc k m, gain (v t π))) / Fintype.card Ω) := by sorry

theorem levelTail {V : Type} [Fintype V] {m D t : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {F : (Fin m ≃ V) → ℝ} (hd : interactionModel D H Δ charge) (hp : pinned F)
    (ht : t ∈ Ioc 0 m) {α : ℝ} (ha : 0 < α) :
    mean F 1 (fun π => if α < level Δ π t then 1 else 0) ≤ levelCost m D t α := by sorry

theorem shortOrders {V : Type} [Fintype V] {m D k j : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    (hd : terminalModel D H Δ charge) (hp : sparse m k D) (hm : 0 < m) (hj : j ≤ m)
    {L α : ℝ} (hL : 1 ≤ L) (ha : α ∈ Set.Ioc (0:ℝ) (1/2)) :
    (∑ π : Fin m ≃ V, if moderate Δ j L π then
        Real.exp (∑ t ∈ Ioc 0 m, stepLog Δ π t) else 0) ≤
      partition (orderGain m k (block m) Δ) 1 * shortCost m D k j L α := by sorry

theorem exteriorAssignment {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (a : Fin m → V) :
    (∑ π ∈ assigned (fun σ : Fin m ≃ V => σ) (block m q) a, exteriorWeight Δ q L π) ≤
      partition (orderGain m k (block m) Δ) 1 * moveCost m D k q L α γ δ τ := by sorry

theorem exteriorFiber {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (I : Finset V) (hi : I.card = q) :
    (∑ π ∈ univ.filter (fun π : Fin m ≃ V => sites (block m) π q = I),
        exteriorWeight Δ q L π) ≤ q.factorial * (partition (orderGain m k (block m) Δ) 1 *
        moveCost m D k q L α γ δ τ) := by sorry

open Filter Topology

theorem pointScales (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (sparsityScale (n i) (d i))) atTop atTop ∧ ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      pointData (n i) (d i) (m i) (initialCut (n i) (d i) (m i)) (terminalCut (n i))
        (Real.log y) y (sizeScale (n i)) := by sorry

theorem terminalScales {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let D := 2*d*(d+1)
    j ≤ m ∧ sparse m k D ∧ ∀ q ∈ Ioc j (min (4*D) m),
        moveRegime m D k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2) := by sorry

theorem shortScale {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let A := shortCost m (2*d*(d+1)) k j (3*s) (1/s^5)
    A ≤ Real.exp (3*s*k + b^6) ∧ ((d:ℝ)^2/n ≤ s → k = 0 ∧ A ≤ (1+1/s)^2) := by sorry

theorem moveScale {n d m k j q : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m)) (hi : innerProduct m q ≤ (4:ℝ)^q) :
    let W := moveCost m (2*d*(d+1)) k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
    0 < W ∧ Real.log W + q*Real.log m ≤ 3*s*k + q*(2*Real.log 2 + 10/s) := by sorry

theorem terminalLoss {n d m k j q : ℕ} {s y b z : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    let a := outerParameter n d z
    let r := ⌈2*(q:ℝ)*Real.exp (-(3*s))⌉₊
    0 < a ∧ a ≤ z ∧ 1 + 2*Real.log (2*q) + Real.log n + r*Real.log (z/a) +
      Real.log (series 0 z) + n*Real.log (series 0 a) ≤ 90*q/s := by sorry

theorem smoothRoot {n d m j : ℕ} {s y b : ℝ} (h : pointData n d m 0 j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) :
    ∃ (r : ℕ) (c u : ℝ), smoothRegime m (d-1) (2*d*(d+1)) 0 r r c u 1 ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) 0 r r ((d:ℝ)/(n-1:ℝ)) c u 1 ≤
      10*bulkError n d m + 10/s := by sorry

theorem smoothFar {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2) :
    ∃ (r : ℕ) (E : ℝ), smoothRegime m (d-1) (2*d*(d+1)) k r 0 0 0 E ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) k r 0 ((d:ℝ)/(n-1:ℝ)) 0 0 E ≤
      b^20 + y^8*((d:ℝ)^2/n) := by sorry

theorem stationaryProfile {θ : ℝ} (hθ : 0 < θ) :
    ∃ z : ℝ, 0 < z ∧ degreeMean z = θ ∧ profile θ = rate θ z := by sorry

theorem extremeSign (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 ≤ extremeRate c ∧ extremeRate c ≤ 2*c^2 ∧ (extremeRate c = 0 ↔ c ≤ multiplier u) ∧
      (0 < extremeRate c ↔ multiplier u < c) := by sorry

theorem rootExponent {n d q : ℕ} {s c : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hs : 0 < s) (hc : 0 < c) (hx : sizeError n d s c ≤ 1) :
    let θ := 2*(q:ℝ)/d
    ∃ z : ℝ, 0 < z ∧ z ≤ θ*(θ+1) ∧ q*(Real.log ((d:ℝ)^2/n)+rate θ z+100/s) ≤
      d*(extremeRate c + degreeCut c*sizeError n d s c) := by sorry

theorem growingExponent {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) (hq : 0 < q) (s : ℝ) :
    let θ := 2*(q:ℝ)/d
    q*(Real.log ((d:ℝ)^2/n)+rate θ (θ^2)+100/s) ≤ 2*Real.exp (100/s)*largeRate n d := by sorry

theorem growingErrors {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hs : n ≤ d^2) : 2*(b^20+y^8*((d:ℝ)^2/n)) + 4*k + 3*s*k + b^6 + b + 1 ≤
      (1/s)*largeRate n d := by sorry

theorem rootApproach (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i) (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      let b := sizeScale (n i)
      let s := Real.log y
      pointData (n i) (d i) (m i) 0 (terminalCut (n i)) s y b ∧
      2 ≤ d i ∧ b^8 ≤ d i ∧ (d i:ℝ)^2/n i ≤ s ∧
      200*((d i:ℝ)-1)^2 * harmonicTail (m i) 0 ≤ m i ∧
      bulkError (n i) (d i) (m i) ≤ 1 ∧ sizeError (n i) (d i) s c ≤ 1 ∧
      degreeCut c*sizeError (n i) (d i) s c + 1/s ≤ ε := by sorry

theorem typicalProfiles (z : ℝ) (hz : 0 < z) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (D : Finset V) (d : ℕ), D.card = d → 1 ≤ d →
        ∃ T : Finset (V → ℕ),
          (∀ j ∈ T, (∀ v, v ∉ D → j v = 0) ∧ Even (∑ v,j v) ∧ degreeEnergy z d j ≤ C*d) ∧
          c*(series 0 z)^d ≤ ∑ j ∈ T, degreeMass z j := by sorry

theorem criticalOptimization : ∃ u : ℝ, (0 < u ∧ 3*degreeMean u = 2*Real.log (series 0 u)) ∧
      (∀ z : ℝ, 0 < z ∧ 3*degreeMean z = 2*Real.log (series 0 z) → z = u) ∧
      sSup (profile '' Set.Ioi 0) = -2*Real.log (multiplier u) ∧
      profile (degreeMean u) = -2*Real.log (multiplier u) ∧
      rate (degreeMean u) u = -2*Real.log (multiplier u) := by sorry

theorem criticalBracket {u : ℝ} (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u)) :
    7.085552745 < u ∧ u < 7.085552747 ∧
      0.95481750 < multiplier u ∧ multiplier u < 0.95481752 := by sorry

end RankTiltChallenge
