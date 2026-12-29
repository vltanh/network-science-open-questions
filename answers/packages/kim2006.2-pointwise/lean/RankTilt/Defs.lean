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
def partition {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) : ℝ :=
  ∑ x, Real.exp (b * F x)

/-- Law obtained by exponential reweighting of uniform orders. -/
def tilted {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ :=
  Real.exp (b * F x) / partition F b

/-- Mean of a statistic under the tilted law. -/
def mean {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (g : Ω → ℝ) : ℝ :=
  ∑ x, tilted F b x * g x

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
def series (k : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, z^n / ((Nat.factorial n : ℝ) * Nat.factorial (n+k))

/-- Mean degree at a given positive parameter. -/
def degreeMean (z : ℝ) : ℝ := z * series 1 z / series 0 z

/-- Logarithmic contribution per residual edge before minimization in z. -/
def rate (θ z : ℝ) : ℝ :=
  3 * Real.log θ - 3 + 2 * Real.log 2 + 2 / θ * Real.log (series 0 z) - 2 * Real.log z

/-- Degree multiplier evaluated at a positive solution of the stationary equation. -/
def multiplier (z : ℝ) : ℝ :=
  z / (2 * degreeMean z * Real.sqrt (degreeMean z))

/-- The first t ranks are live. The index i runs from zero through m-1. -/
def alive (t i : ℕ) : ℝ := if i < t then 1 else 0

/-- Signed test of two disjoint rank exchanges at time t. -/
def swapTest (t i j k l : ℕ) : ℝ :=
  (alive t i - alive t j) * (alive t k - alive t l)

/-- Covariance of one live indicator at two times under a uniform rank. -/
def covariance (m s t : ℕ) : ℝ :=
  (min s t : ℕ) / (m : ℝ) - (s : ℝ) * t / (m : ℝ)^2

/-- Main term from a pair of adjacent edges in the drift. -/
def kernel (m t : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 m, covariance m s t ^ 2 / (s : ℝ)

/-- Truncated logarithmic gain, continued linearly at three quarters. -/
def gain (x : ℝ) : ℝ :=
  if x ≤ 3/4 then -Real.log (1-x) else -Real.log (1-3/4) + 4*(x-3/4)

/-- Slope at the point of expansion for the truncated logarithm. -/
def gainSlope (x : ℝ) : ℝ := 1 / (1 - min x (3/4))

/-- Smooth exponent for a list of per-step forbidden proportions. -/
def smooth {Ω : Type} (m : ℕ) (v : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ t ∈ Icc 1 m, gain (v t x)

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
def sparse (m r D : ℕ) : Prop :=
  D ≤ m ∧ 16 * D * harmonicTail m r ≤ (m:ℝ) ∧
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
def present {V : Type} {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (i : V) : ℝ :=
  alive t (π.symm i).val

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
def rankCost {V : Type} {m : ℕ} (π : Fin m ≃ V) (i : V) : ℝ :=
  harmonicTail m (π.symm i).val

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
def pairNoise (m D : ℕ) (a : ℝ) : ℝ :=
  1/(m:ℝ) + a + a^2 * (D:ℝ)^2

/-- Variance scale for the change of the pair exponent under a bounded permutation. -/
def pairVariance (m D : ℕ) (a : ℝ) : ℝ :=
  a^2 * D * (1 + D * pairNoise m D a)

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
def pairCorrection (m ℓ : ℕ) : ℝ :=
  (ℓ:ℝ)^3/m * (1-1/(m:ℝ)^2)/24 -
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
def quadRegime (A D K p b : ℝ) : Prop :=
  0 ≤ K ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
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
def loadCap (m D t : ℕ) : ℝ :=
  4*(D:ℝ)*t*pinFactor 200 m + 16 * Real.log (m+1:ℝ)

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
def exceptional (m D h : ℕ) : ℝ :=
  2*(m:ℝ)^2/(m+1:ℝ)^8 + (m:ℝ)*D*(h*pinFactor 200 m)^2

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
def residualCoeff (m ℓ D t : ℕ) (q : ℝ) : ℝ :=
  4 + (8*loadCap m D t + (1-q)*t)*((ℓ:ℝ)/m)

/-- Common scale of the single time exponential parameters at mixing weight u. -/
def timeScale (m r t : ℕ) (u : ℝ) : ℝ :=
  harmonicTail m r / ((1-u)*t)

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
def levelCost (m D t : ℕ) (α : ℝ) : ℝ :=
  t * (2:ℝ)^t * (m * pinFactor 200 m) *
    (D * pinFactor 200 m)^⌈α*((t:ℝ)-1)⌉₊

/-- Moment cost of the number of times with high forbidden fraction. -/
def visitCost (m D : ℕ) (L α : ℝ) : ℝ :=
  1 + ∑ t ∈ Ioc 1 m, Real.exp (2*L*t)*levelCost m D t α

/-- Weight of all orders without an almost blocked step after rank j. -/
def shortCost (m D k j : ℕ) (L α : ℝ) : ℝ :=
  Real.exp (L*k) * Real.sqrt (visitCost m D L α) *
    (1 + ∑ t ∈ Ioc 1 j, (2*(t:ℝ))^t * Real.sqrt (levelCost m D t (1/2)))

/-- The singular product coming from the pairs inside the forced set. -/
def innerProduct (m q : ℕ) : ℝ :=
  ∏ t ∈ Ioc q m, (1-((q:ℝ)/t)^2)⁻¹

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
def sizeError (n d : ℕ) (s c : ℝ) : ℝ :=
  |Real.log ((d:ℝ)^2/n)-2*Real.log c|+100/s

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
