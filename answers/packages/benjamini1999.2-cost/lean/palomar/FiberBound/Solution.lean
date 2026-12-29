module

public import FiberBound.Threshold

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

/-- Theorem 1 `thm:degreeFour`.
A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by
  exact FiberBound.degreeFour

/-- Theorem 2 `thm:closedRegion`.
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

/-- Theorem 2, partition formulation `thm:closedRegion`.
The equivalent limit region using finite-cell laws. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by
  exact FiberBound.closedRegion x y

/-- Theorem 3 `thm:universal`.
Universal comparison, ratio bound and normalized discrepancy bound. -/
theorem universal {G V : Type} [Group G] [Countable V] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧
      0 < a ∧ a ≤ S.card ∧ b ≤ a ∧ S.card * a / (2*S.card-a) ≤ b ∧
      a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*S.card := by
  exact FiberBound.universal R e S he hs

/-- Theorem 4 `thm:strictBound`.
The lower curve and discrepancy bound are strict at each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by
  exact FiberBound.strictBound R e S he hs a b ha hb had

/-- Theorems 3 and 4, bond formulation `thm:strictBound`.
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

/-- Corollary 5 `cor:sharpFactor`.
Ratios approach one half along nonamenable Cayley graphs. -/
theorem sharpFactor (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ b < (1/2+ε)*a := by
  exact FiberBound.sharpFactor ε hε

/-- Corollary 6 `cor:sharpDiscrepancy`.
The normalized discrepancy approaches its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by
  exact FiberBound.sharpDiscrepancy ε hε

/-- Lemma 7 `lem:completion`.
Completing cells and taking finite connected components preserve the supremum. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by
  exact FiberBound.completion R e S he

/-- Equation (2) `eq:transport`.
Inversion interchanges sent and received mass. -/
theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by
  exact FiberBound.transport F hi

/-- Proposition 8 `prop:translateBound`.
Minimum-priority translates give an invariant partition from a finite score. -/
theorem translateBound {G V : Type} [Group G] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) ≤ b := by
  exact FiberBound.translateBound R e S he hs t ht

/-- Proposition 9 `prop:isolatedBound`.
Independent marks reassign isolated vertices and yield a quantitative gain. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by
  exact FiberBound.isolatedBound R e S he hs t ht u hu

/-- Proposition 10 `prop:nonattainment`.
Some invariant finite-cluster law strictly improves any given one on an infinite graph. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by
  exact FiberBound.nonattainment R e S he b hb

/-- Theorem 11 `thm:strictGap`.
Complement ports give a strict gap and periodic partitions approach the threshold. -/
theorem strictGap (H : Type) [Group H] [Fintype H] (k : ℕ)
    (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G) (a b : ℝ),
      presentation e S ∧ S.card = k^2 ∧
      IsLUB (finiteMeans H) a ∧ IsLUB (invariantMeans e) b ∧ IsLUB (periodicMeans e) b ∧
      b ∉ invariantMeans e ∧ b < a ∧ a < S.card ∧
      a = 2*(k:ℝ)^3/(k^2+1) ∧ b = 2*(k:ℝ)*(1-2/(k+1)^2) := by
  exact FiberBound.strictGap H k hk hH

/-- Lemma 12 `lem:cayleyModel`.
The complement ports admit a Cayley presentation containing the tree shifts. -/
theorem cayleyModel (H : Type) [Group H] [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G),
      presentation e S ∧ S.card = k^2 := by
  exact FiberBound.cayleyModel H k hk hH

/-- Lemma 13 `lem:piece`.
Local edge charges are bounded by the piece budget and are strict at zero input. -/
theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by
  exact FiberBound.piece k m c x f u hk hu hu' h

/-- Equation (3) `eq:projected`.
Cancel outgoing and incoming charges over the occupied tree. -/
theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by
  exact FiberBound.projected S k u m c x f hk hu hu' ha hr hf

/-- Proposition 14 `prop:finiteThreshold`.
Fully branched balls with partial leaf fibers give the finite supremum. -/
theorem finiteThreshold (H : Type) [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    IsLUB (finiteMeans H) (2 * single k) := by
  exact FiberBound.finiteThreshold H k hk hH

/-- Equation (4) `eq:singleBudget`.
The single-set budget is bounded by the target rate times the piece size. -/
theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by
  exact FiberBound.singleBudget k m hk hm

/-- Equation (5) `eq:singleBall`.
The ball edge counts converge to the claimed density. -/
theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by
  exact FiberBound.singleBall k hk

/-- Equation (6) `eq:partition`.
Total piece budget for every partition of a fiber. -/
theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by
  exact FiberBound.partition S k m hk hm ht

/-- Proposition 15 `prop:invariantUpper`.
Averaging the packed budget gives a strict bound on every invariant partition law. -/
theorem invariantUpper {H : Type} [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (d : ℝ) (hd : d ∈ invariantMeans e) :
    d < 2 * packed k / (k+1) := by
  exact FiberBound.invariantUpper e S he k hk hH d hd

/-- Equation (7) `eq:periodicInvariant`.
Periodic means are invariant finite-cell means. -/
theorem periodicInvariant {H : Type} {G : Type} [Group G] (e : G ≃ Vertex H) :
    periodicMeans e ⊆ invariantMeans e := by
  exact FiberBound.periodicInvariant e

/-- Proposition 16 `prop:periodicConstruction`.
Involutions on a finite state space orient and cut the active lines periodically. -/
theorem periodicConstruction {H : Type} [Group H] [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ periodicMeans e, 2 * packed k / (k+1) - 4*(k:ℝ)^2/((k+1)^2*n) ≤ d := by
  exact FiberBound.periodicConstruction e S he k hk hH n hn

/-- Equation (8) `eq:cuts`.
The degree contribution for a general cut fraction. -/
theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by
  exact FiberBound.cuts k e hk

/-- Equation (9) `eq:separation`.
The threshold gap and the edge-isoperimetric constant are positive. -/
theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by
  exact FiberBound.separation k hk

/-- Lemma 17 `lem:selector`.
Selectors on independent uniform flags agree at most at the mean Jaccard rate. -/
theorem selector {Q : Type} [Fintype Q] (J : Finset Q) (hJ : J.Nonempty)
    (f g : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen J σ) (hg : ∀ τ, g τ ∈ chosen J τ) :
    (𝔼 σ, 𝔼 τ, if f σ = g τ then (1:ℝ) else 0) ≤
      𝔼 σ, 𝔼 τ, ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card := by
  exact FiberBound.selector J hJ f g hf hg

/-- Theorem 18 `thm:flagFamily`.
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

/-- Equation (12) `eq:additiveExamples`.
The single-label construction approaches discrepancy one sixth of the degree. -/
theorem additiveExamples (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ (1/6-ε)*S.card < a-b := by
  exact FiberBound.additiveExamples ε hε

/-- Theorem 19 `thm:sharpEnvelope`.
The mixed construction approaches the lower curve at any interior abscissa. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by
  exact FiberBound.sharpEnvelope x ε hx hx' hε n

/-- Equation (17) `eq:envelopeEstimate`.
Finite parameters give explicit errors at arbitrarily large degrees. -/
theorem envelopeEstimate (r N q : ℕ) (hr : 2 ≤ r) (hn : r < N) (hq : N ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧
      r / (N:ℝ) ≤ a/S.card ∧
      b/S.card < (r/(N:ℝ))/(2-r/(N:ℝ)) + 3/(r*(r/(N:ℝ))^2) + 3*(r:ℝ)^2/(q-r:ℝ) + δ := by
  exact FiberBound.envelopeEstimate r N q hr hn hq δ hδ n

end FiberBoundChallenge
