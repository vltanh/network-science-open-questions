module

public import FiberBound.AxisDensity
public import FiberBound.AxisExact
public import FiberBound.Cartesian
public import FiberBound.CubicSmall
public import FiberBound.Growth
public import FiberBound.Interval
public import FiberBound.VMarginal

public section
open Finset MeasureTheory FiberBound
open scoped Classical BigOperators

namespace FiberBoundChallenge

/-- Equation (1) `eq:isoperimetry`.
The finite-score supremum and edge-boundary infimum sum to the degree. -/
theorem isoperimetry {G V : Type} [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (a : ℝ) :
    IsLUB (finiteScores R) a ↔ IsGLB (boundaryRatios e S) (S.card-a) := by
  exact FiberBound.isoperimetry R e S he a

/-- Equation (7) `thm:degreeFour`.
A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by
  exact FiberBound.degreeFour

/-- Theorem F `thm:closedRegion`.
The normalized limit region for invariant open-bond laws with finite clusters. -/
theorem bondRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
        (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (a b : ℝ),
        cayley R e S ∧ n < S.card ∧ IsGLB (boundaryRatios e S) (S.card-a) ∧
        IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by
  exact FiberBound.bondRegion x y

/-- Theorem F, partition formulation `thm:closedRegion`.
The equivalent limit region using finite-cell laws. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by
  exact FiberBound.closedRegion x y

/-- Theorem B `thm:universal`.
Universal comparison, ratio bound and normalized discrepancy bound. -/
theorem universal {G V : Type} [Group G] [Countable V] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧
      0 < a ∧ a ≤ S.card ∧ b ≤ a ∧ S.card * a / (2*S.card-a) ≤ b ∧
      a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*S.card := by
  exact FiberBound.universal R e S he hs

/-- Theorem C `thm:strictBound`.
The lower curve and discrepancy bound are strict at each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by
  exact FiberBound.strictBound R e S he hs a b ha hb had

/-- Theorem C, bond formulation `thm:strictBound`.
The direct bond threshold, its nonattainment and its finite-degree improvement. -/
theorem bondThreshold {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsGLB (boundaryRatios e S) (S.card-a) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (bondScores R e S) b ∧ b ∉ bondScores R e S ∧ 0 < a ∧ a ≤ S.card ∧
      b ≤ a ∧ S.card*a/(2*S.card-a) ≤ b ∧ a/2 < b ∧
      a-b < (3-2*Real.sqrt 2)*S.card ∧
      (a < S.card → S.card*a/(2*S.card-a) +
        Real.exp (-Real.log (2*S.card)/(1-a/S.card))/8 ≤ b) := by
  exact FiberBound.bondThreshold R e S he hs

/-- Corollary 21 `cor:sharpFactor`.
Ratios approach one half along nonamenable Cayley graphs. -/
theorem sharpFactor (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ b < (1/2+ε)*a := by
  exact FiberBound.sharpFactor ε hε

/-- Corollary 22 `cor:sharpDiscrepancy`.
The normalized discrepancy approaches its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by
  exact FiberBound.sharpDiscrepancy ε hε

/-- Lemma 3 `lem:completion`.
Completing cells and taking finite connected components preserve the supremum. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by
  exact FiberBound.completion R e S he

/-- Equation (11) `eq:transport`.
Inversion interchanges sent and received mass. -/
theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by
  exact FiberBound.transport F hi

/-- Proposition 10 `prop:translateBound`.
Minimum-priority translates give an invariant partition from a finite score. -/
theorem translateBound {G V : Type} [Group G] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) ≤ b := by
  exact FiberBound.translateBound R e S he hs t ht

/-- Proposition 11 `prop:isolatedBound`.
Independent marks reassign isolated vertices and yield a quantitative gain. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by
  exact FiberBound.isolatedBound R e S he hs t ht u hu

/-- Proposition 4 `prop:nonattainment`.
Some invariant finite-cluster law strictly improves any given one on an infinite graph. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by
  exact FiberBound.nonattainment R e S he b hb

/-- Theorem 12 `thm:strictGap`.
Complement ports give a strict gap and periodic partitions approach the threshold. -/
theorem strictGap (H : Type) [Group H] [Fintype H] (k : ℕ)
    (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G) (a b : ℝ),
      presentation e S ∧ S.card = k^2 ∧
      IsLUB (finiteMeans H) a ∧ IsLUB (invariantMeans e) b ∧ IsLUB (periodicMeans e) b ∧
      b ∉ invariantMeans e ∧ b < a ∧ a < S.card ∧
      a = 2*(k:ℝ)^3/(k^2+1) ∧ b = 2*(k:ℝ)*(1-2/(k+1)^2) := by
  exact FiberBound.strictGap H k hk hH

/-- Lemma 13 `lem:cayleyModel`.
The complement ports admit a Cayley presentation containing the tree shifts. -/
theorem cayleyModel (H : Type) [Group H] [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G),
      presentation e S ∧ S.card = k^2 := by
  exact FiberBound.cayleyModel H k hk hH

/-- Lemma 14 `lem:piece`.
Local edge charges are bounded by the piece budget and are strict at zero input. -/
theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by
  exact FiberBound.piece k m c x f u hk hu hu' h

/-- Equation (14) `eq:projected`.
Cancel outgoing and incoming charges over the occupied tree. -/
theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by
  exact FiberBound.projected S k u m c x f hk hu hu' ha hr hf

/-- Proposition 15 `prop:finiteThreshold`.
Fully branched balls with partial leaf fibers give the finite supremum. -/
theorem finiteThreshold (H : Type) [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    IsLUB (finiteMeans H) (2 * single k) := by
  exact FiberBound.finiteThreshold H k hk hH

/-- Equation (15) `eq:singleBudget`.
The single-set budget is bounded by the target rate times the piece size. -/
theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by
  exact FiberBound.singleBudget k m hk hm

/-- Equation (16) `eq:singleBall`.
The ball edge counts converge to the claimed density. -/
theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by
  exact FiberBound.singleBall k hk

/-- Equation (17) `eq:partition`.
Total piece budget for every partition of a fiber. -/
theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by
  exact FiberBound.partition S k m hk hm ht

/-- Proposition 16 `prop:invariantUpper`.
Averaging the packed budget gives a strict bound on every invariant partition law. -/
theorem invariantUpper {H : Type} [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (d : ℝ) (hd : d ∈ invariantMeans e) :
    d < 2 * packed k / (k+1) := by
  exact FiberBound.invariantUpper e S he k hk hH d hd

/-- Equation (18) `eq:periodicInvariant`.
Periodic means are invariant finite-cell means. -/
theorem periodicInvariant {H : Type} {G : Type} [Group G] (e : G ≃ Vertex H) :
    periodicMeans e ⊆ invariantMeans e := by
  exact FiberBound.periodicInvariant e

/-- Proposition 17 `prop:periodicConstruction`.
Involutions on a finite state space orient and cut the active lines periodically. -/
theorem periodicConstruction {H : Type} [Group H] [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ periodicMeans e, 2 * packed k / (k+1) - 4*(k:ℝ)^2/((k+1)^2*n) ≤ d := by
  exact FiberBound.periodicConstruction e S he k hk hH n hn

/-- Equation (19) `eq:cuts`.
The degree contribution for a general cut fraction. -/
theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by
  exact FiberBound.cuts k e hk

/-- Equation (20) `eq:separation`.
The threshold gap and the edge-isoperimetric constant are positive. -/
theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by
  exact FiberBound.separation k hk

/-- Lemma 18 `lem:selector`.
Selectors on independent uniform flags agree at most at the mean Jaccard rate. -/
theorem selector {Q : Type} [Fintype Q] (J : Finset Q) (hJ : J.Nonempty)
    (f g : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen J σ) (hg : ∀ τ, g τ ∈ chosen J τ) :
    (𝔼 σ, 𝔼 τ, if f σ = g τ then (1:ℝ) else 0) ≤
      𝔼 σ, 𝔼 τ, ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card := by
  exact FiberBound.selector J hJ f g hf hg

/-- Theorem 19 `thm:flagFamily`.
The flag Cayley graph has the stated degree and bounds on both thresholds. -/
theorem flagFamily (M Q : Type) [Group M] [Fintype M] [Fintype Q] (J : Finset Q)
    (m q r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hM : Fintype.card M = m) (hQ : Fintype.card Q = q) (hJ : J.card = r) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Flag M Q) (S : Finset G) (a b d : ℝ),
      cayley (joined J) e S ∧ d = S.card ∧ 0 < d ∧
      d = r * (m-1:ℝ) * (Fintype.card (Equiv.Perm Q) * (r:ℝ) / q) ∧
      IsLUB (finiteScores (joined (M := M) J)) a ∧ IsLUB (lawScores (joined J) e) b ∧
      d / r ≤ a ∧ a ≤ d * ((m+1:ℝ) / (r*(m-1:ℝ))) ∧
      d / (2*r-1:ℝ) ≤ b ∧
      b ≤ d * (1 / (2*r-1:ℝ) + (r-1:ℝ)^2/(r*(2*r-1:ℝ)*(q-1:ℝ)) + 2/(r*(m-1:ℝ))) := by
  exact FiberBound.flagFamily M Q J m q r hm hr hM hQ hJ

/-- Equation (23) `eq:additiveExamples`.
The single-label construction approaches discrepancy one sixth of the degree. -/
theorem additiveExamples (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ (1/6-ε)*S.card < a-b := by
  exact FiberBound.additiveExamples ε hε

/-- Theorem 20 `thm:sharpEnvelope`.
The mixed construction approaches the lower curve at any interior abscissa. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by
  exact FiberBound.sharpEnvelope x ε hx hx' hε n

/-- Equation (28) `eq:envelopeEstimate`.
Finite parameters give explicit errors at arbitrarily large degrees. -/
theorem envelopeEstimate (r N q : ℕ) (hr : 2 ≤ r) (hn : r < N) (hq : N ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧
      r / (N:ℝ) ≤ a/S.card ∧
      b/S.card < (r/(N:ℝ))/(2-r/(N:ℝ)) + 3/(r*(r/(N:ℝ))^2) + 3*(r:ℝ)^2/(q-r:ℝ) + δ := by
  exact FiberBound.envelopeEstimate r N q hr hn hq δ hδ n

open FiberBound.Virtual FiberBound.Virtual.Marginal FiberBound.Cubic

/-- Theorem H `thm:virtuallyFree`.
Given a free subgroup and a transversal, finite programs determine both thresholds. -/
theorem virtuallyFree {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (u : FreeGroup A →* G) (g : H → G)
    (hg : Function.Bijective (fun v : Site A H => u v.1 * g v.2))
    (S : Finset G) (hs : 1 ∉ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (ht : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (B : Window A) (a b : ℚ),
      (∀ x j, e.symm (x,j) = u x⁻¹ * g j) ∧ treeChart R e S ∧ covers R B ∧
      IsLeast (finiteProgram R B) a ∧ IsGreatest (invariantProgram R B) b ∧
      IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (periodic R e) b ∧ IsLUB (bondScores R e S) b := by
  exact FiberBound.Virtual.virtuallyFree u g hg S hs hi ht

/-- Theorem I `thm:marginalExact`.
The compact projection of the balanced program equals the closures of both pattern sets. -/
theorem marginalExact {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) :
    IsCompact (program T) ∧ closure (finiteLaws e q) = program T ∧
      closure (laws e q) = program T := by
  exact FiberBound.Virtual.Marginal.marginalExact R e S he q B hb T hT

/-- Corollary 1 `cor:signedOptimum`.
A signed rational test has a rational maximum on the projection and the same supremum for both law classes. -/
theorem signedOptimum {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) (c : Shape I → ℚ) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = ∑ o, (c o:ℝ) * readout T (fun s => w s) o ∧
      IsGreatest (payoffs c (program T)) b ∧ IsLUB (payoffs c (finiteLaws e q)) b ∧
      IsLUB (payoffs c (laws e q)) b := by
  exact FiberBound.Virtual.Marginal.signedOptimum R e S he q B hb T hT c

/-- Main theorem `thm:degreeThree`.
The decagon graph is cubic with boundary infimum 6/11 and bond threshold 12/5. -/
theorem degreeThree :
    Countable Corner ∧ Infinite Corner ∧
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 ∧ IsGLB (boundaryRatios e S) (6/11) ∧
      IsLUB (finiteScores joined) (27/11) ∧ IsLUB (bondScores joined e S) (12/5) ∧
      12/5 ∉ bondScores joined e S ∧ 12/5 < (S.card:ℝ) - 6/11 := by
  exact FiberBound.Cubic.degreeThree

/-- Lemma 23 `lem:windowExists`.
A connected finite window covers the edge table. -/
theorem windowExists {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) : ∃ B : Window A, covers R B := by
  exact FiberBound.Virtual.windowExists R e S he

/-- Lemma 24 `lem:queryWindow`.
A common window covers all translates of the query by the coset representatives. -/
theorem queryWindow {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) :
    ∃ (B : Window A) (T : H → I → Slot B H), covers R B ∧ table e q T := by
  exact FiberBound.Virtual.Marginal.queryWindow R e S he q

/-- Lemma 25 `lem:coneCriterion`.
Feasible potentials characterize the upper bounds on mean degrees of finite sets. -/
theorem coneCriterion {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) (t : ℝ) :
    t ∈ finiteProgram R B ↔ ∀ x ∈ finiteScores R, x ≤ t := by
  exact FiberBound.Virtual.coneCriterion R e S he B hb t

/-- Proposition 26 `prop:finiteExact`.
A rational minimizing potential certifies the finite threshold and the boundary infimum. -/
theorem finiteExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (a : ℚ) (U : Dir A → Mask B H → ℚ),
      potential R B a (fun d s => U d s) ∧ IsLeast (finiteProgram R B) a ∧
      IsLUB (finiteScores R) (a:ℝ) ∧ IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) := by
  exact FiberBound.Virtual.finiteExact R e S he B hb

/-- Lemma 27 `lem:tagFrequencies`.
An invariant finite-cell partition supplies balanced one-site and edge frequencies. -/
theorem tagFrequencies {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    lawScores R e ⊆ invariantProgram R B := by
  exact FiberBound.Virtual.tagFrequencies R e S he B hb

/-- Lemma 28 `lem:phaseCut`.
Rational frequencies give periodic finite-cell partitions with arbitrarily small loss in degree. -/
theorem phaseCut {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B)
    (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ periodic R e, value R (B := B) (fun s => w s) - ε < z := by
  exact FiberBound.Virtual.phaseCut R e S he B hb w p hp ε hε

/-- Proposition 29 `prop:invariantExact`.
The rational maximum of the tag program equals the periodic, partition and bond suprema. -/
theorem invariantExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = value R (B := B) (fun s => w s) ∧ IsGreatest (invariantProgram R B) b ∧
      IsLUB (periodic R e) b ∧ IsLUB (lawScores R e) b ∧ IsLUB (bondScores R e S) b := by
  exact FiberBound.Virtual.invariantExact R e S he B hb

/-- Lemma 5 `lem:decagonModel`.
A dihedral permutation action realizes the decagon graph as a cubic Cayley graph. -/
theorem decagonModel :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 := by
  exact FiberBound.Cubic.decagonModel

/-- Lemma 6 `lem:portPrice`.
The weight paid to a piece with a full port bounds its internal edges and full ports. -/
theorem portPrice (M : Finset Seat) (h : (fullPorts M).Nonempty) :
    22 * cycleCount M + 2 * #(fullPorts M) + 40 ≤ 27 * M.card := by
  exact FiberBound.Cubic.portPrice M h

/-- Proposition 7 `prop:decagonFinite`.
Tree balls with partial leaf decagons approach the finite upper bound 27/11. -/
theorem decagonFinite : IsLUB (finiteScores joined) (27/11) := by
  exact FiberBound.Cubic.decagonFinite

/-- Proposition 8 `prop:decagonInvariant`.
Packing the fiber costs and cutting periodic lines give the invariant threshold 12/5. -/
theorem decagonInvariant {G : Type} [Group G] (e : G ≃ Corner) (S : Finset G)
    (he : decagonChart e S) :
    IsLUB (periodicDecagon e) (12/5) ∧ IsLUB (lawScores joined e) (12/5) ∧
    IsLUB (bondScores joined e S) (12/5) := by
  exact FiberBound.Cubic.decagonInvariant e S he

/-- Proposition 9 `prop:lowDegree`.
Cayley graphs of degree at most two have both suprema equal to their degree. -/
theorem lowDegree {V G : Type} [Countable V] [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hd : S.card ≤ 2) :
    IsLUB (finiteScores R) S.card ∧ IsLUB (bondScores R e S) S.card := by
  exact FiberBound.Cubic.lowDegree R e S he hd

open FiberBound.Axis

/-- Theorem J `thm:tilingCriterion`.
The invariant supremum reaches the finite bound exactly for integer tiles. -/
theorem tilingCriterion (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      IsLUB (Virtual.periodic (adjacent A) frame) (b:ℝ) ∧
      IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
      (b:ℝ) ≤ 2*A.card ∧ ((b:ℝ) = 2*A.card ↔ tiles A) := by
  exact FiberBound.Axis.tilingCriterion A h₀ h₁

/-- Corollary 2 `cor:packingBounds`.
The supremum of periodic coverage bounds the gap from both sides. -/
theorem packingBounds (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (b : ℝ) (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b) :
    ∃ δ ∈ Set.Icc (0:ℝ) 1,
      IsLUB {ρ : ℝ | ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ 0 < P ∧
        repeats T P ∧ ρ = covered A T P} δ ∧
      2+(2*(A.card:ℝ)-2)*δ ≤ b ∧
      2*(A.card:ℝ)*(1-δ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) ∧
      (δ = 1 ↔ tiles A) := by
  exact FiberBound.Axis.packingBounds A h₀ h₁ b hb

/-- Lemma 30 `lem:axisGraph`.
Signed jumps for primitive offsets generate the free group and give degree 2k². -/
theorem axisGraph (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    Virtual.treeChart (adjacent A) frame (jumps A) ∧
    (jumps A).card = 2*A.card^2 := by
  exact FiberBound.Axis.axisGraph A h₀ h₁

/-- Lemma 31 `lem:gateEstimate`.
A dense finite set contains a packing with explicitly bounded uncovered size. -/
theorem gateEstimate (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) :
    ∃ Q : Finset Words, fits A K Q ∧
      2*(A.card:ℝ)*(K.card - (A.card:ℝ)*Q.card) ≤
        (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)*K.card - ∑ v ∈ K, induced (adjacent A) K v) := by
  exact FiberBound.Axis.gateEstimate A h₀ K

/-- Proposition 32 `prop:axisFinite`.
The finite degree supremum is 2k and the boundary infimum is 2k²−2k. -/
theorem axisFinite (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
    IsGLB (boundaryRatios frame (jumps A)) (2*(A.card:ℝ)^2-2*A.card) := by
  exact FiberBound.Axis.axisFinite A h₀ h₁

/-- Proposition 33 `prop:packingUpper`.
An interval packing bound controls every invariant finite-cluster law. -/
theorem packingUpper (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    ∀ b ∈ bondScores (adjacent A) frame (jumps A),
      2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by
  exact FiberBound.Axis.packingUpper A h₀ h₁ L hL ρ hr

/-- Proposition 34 `prop:packingLower`.
A periodic packing gives periodic finite cells with an explicit degree guarantee. -/
theorem packingLower (A : Finset ℕ) (h₀ : 0 ∈ A)
    (T : Set ℤ) (hp : packing A T) (P : ℕ) (hP : 0 < P) (ht : repeats T P)
    (n : ℕ) (hn : 0 < n) :
    ∃ b ∈ Virtual.periodic (adjacent A) frame,
      (2+(2*(A.card:ℝ)-2)*covered A T P)*(1-1/(n:ℝ)) ≤ b := by
  exact FiberBound.Axis.packingLower A h₀ T hp P hP ht n hn

/-- Lemma 35 `lem:tilePeriod`.
Newman's integer tiling period bound follows by repeating a finite state. -/
theorem tilePeriod (A : Finset ℕ) :
    tiles A ↔ ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ (∀ x, hit A T x) ∧
      0 < P ∧ P ≤ 2^(A.sup id) ∧ repeats T P := by
  exact FiberBound.Axis.tilePeriod A

/-- Corollary 36 `cor:rankTwo`.
The spacing obstruction for the triple gives bounds 5 and 57/10. -/
theorem rankTwo :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      5 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 57/10 ∧ (b:ℝ) < 6 := by
  exact FiberBound.Axis.rankTwo

/-- Theorem K `thm:rankTwoExact`.
The degree-18 example has unattained invariant threshold 104/19 and finite bound 6. -/
theorem rankTwoExact :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    IsLUB (Virtual.periodic (adjacent A) frame) (104/19) ∧
    IsLUB (bondScores (adjacent A) frame (jumps A)) (104/19) ∧
    104/19 ∉ bondScores (adjacent A) frame (jumps A) := by
  exact FiberBound.Axis.rankTwoExact

/-- Proposition 37 `prop:chargeUpper`.
Balancing the charges on horizontal pieces gives the upper bound 104/19. -/
theorem chargeUpper :
    let A : Finset ℕ := {0,1,3}
    ∀ b ∈ bondScores (adjacent A) frame (jumps A), b ≤ 104/19 := by
  exact FiberBound.Axis.chargeUpper

/-- Proposition 38 `prop:trackLower`.
The explicit permutation action gives periodic laws approaching 104/19. -/
theorem trackLower (n : ℕ) (hn : 0 < n) :
    let A : Finset ℕ := {0,1,3}
    ∃ b ∈ Virtual.periodic (adjacent A) frame, 104/19*(1-1/(n:ℝ)) ≤ b := by
  exact FiberBound.Axis.trackLower n hn

/-- Equation (3) `thm:infiniteProfile`.
The largest possible expected root degree at prescribed infinite-cluster probability. -/
theorem infiniteProfile {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    IsLUB (rootScores R e S θ) ((1-θ)*b + θ*S.card) ∧
    ((1-θ)*b + θ*S.card ∈ rootScores R e S θ ↔ θ = 1) := by
  exact FiberBound.infiniteProfile R e S he b hb θ hθ hθ'

/-- Equation (2) `thm:zeroProfile`.
The zero-density slice is the finite-cluster problem. -/
theorem zeroProfile {G V : Type} [Group G] [Countable V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    rootScores R e S 0 = bondScores R e S := by
  exact FiberBound.zeroProfile R e S

/-- Equation (4) `thm:partialPriority`.
Truncated priority assignments and growth into the unassigned vertices. -/
theorem partialPriority {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (u : ℝ) (hu : 0 ≤ u) :
    let L := S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u)
    L ≤ b ∧ (2 < a → L < b) := by
  exact FiberBound.partialPriority R e S he hs a b ha hb u hu

/-- Theorem D `thm:optimizedBound`.
The optimized lower bound and its equality criterion. -/
theorem optimizedBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (had : a < S.card) :
    let β := 1-a/S.card
    let L := S.card*a/(2*S.card-a) + 2*β/(1+β)*Real.exp (-Real.log (a/2) / β)
    2 ≤ b ∧ L ≤ b ∧ (L = b ↔ a = 2) := by
  exact FiberBound.optimizedBound R e S he hs a b ha hb had

/-- Equation (5) `thm:productThresholds`.
Cartesian product degrees and suprema for the specified factors. -/
theorem productThresholds {G V H W : Type} [Group G] [Group H] [Countable V] [Countable W]
    (R : V → V → Prop) (U : W → W → Prop) (e : G ≃ V) (f : H ≃ W) (S : Finset G) (T : Finset H)
    (he : cayley R e S) (hf : cayley U f T) (a b c d : ℝ)
    (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (hc : IsLUB (finiteScores U) c) (hd : IsLUB (bondScores U f T) d) :
    let P := fun x y : V × W => (R x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ U x.2 y.2)
    let J := (S ×ˢ ({1} : Finset H)) ∪ (({1} : Finset G) ×ˢ T)
    cayley P (e.prodCongr f) J ∧ J.card = S.card + T.card ∧
    IsLUB (finiteScores P) (a+c) ∧ IsLUB (bondScores P (e.prodCongr f) J) (b+d) := by
  exact FiberBound.productThresholds R U e f S T he hf a b c d ha hb hc hd

/-- Theorem E `thm:addThresholds`.
Realizable threshold triples add by Cartesian products. -/
theorem addThresholds (d d' : ℕ) (a b a' b' : ℝ)
    (h : realized d a b) (h' : realized d' a' b') :
    realized (d+d') (a+a') (b+b') := by
  exact FiberBound.addThresholds d d' a b a' b' h h'

/-- Theorem G `thm:uniformRegion`.
At every sufficiently large exact degree the whole region is approximated uniformly. -/
theorem uniformRegion (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → x/(2-x) ≤ y → y ≤ x →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by
  exact FiberBound.uniformRegion ε hε

/-- Equation (8) `thm:exactDegreeRegion`.
Limit region at all prescribed sufficiently large degrees. -/
theorem exactDegreeRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by
  exact FiberBound.exactDegreeRegion x y

/-- Equation (6) `thm:everyDegreeGap`.
A uniform positive gap is possible at every degree starting at three. -/
theorem everyDegreeGap (d : ℕ) (hd : 3 ≤ d) :
    realized d ((d:ℝ)-6/11) ((d:ℝ)-3/5) := by
  exact FiberBound.everyDegreeGap d hd

/-- Theorem A `thm:rootInterval`.
All possible mean degrees at a prescribed infinite-cluster probability. -/
theorem rootInterval {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (z : ℝ) :
    z ∈ rootScores R e S θ ↔
      2*θ ≤ z ∧ (z < (1-θ)*b + θ*S.card ∨ θ = 1 ∧ z = S.card) := by
  exact FiberBound.rootInterval R e S he b hb θ hθ hθ' z

/-- Equation (13) `thm:bonusBound`.
The improvement from packing translates of an arbitrary finite witness. -/
theorem bonusBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (F : Finset V) (hF : F.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    let r := (∑ v ∈ F, induced R F v) / F.card
    let C := F.biUnion fun v =>
      F.map (e.symm.trans ((Equiv.inv G).trans (Equiv.mulLeft (e.symm v)))).toEmbedding
    S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u) +
      max 0 (r-2)*(F.card*(Real.exp (-u*F.card)*(1/C.card))) ≤ b := by
  exact FiberBound.bonusBound R e S he hs a b ha hb F hF u hu

end FiberBoundChallenge
