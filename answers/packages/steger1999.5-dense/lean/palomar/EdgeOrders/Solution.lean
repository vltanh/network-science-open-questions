module

public import EdgeOrders.Comparison
public import EdgeOrders.Centered
public import EdgeOrders.Extremal
public import EdgeOrders.Sampler
public import EdgeOrders.Contact
public import EdgeOrders.Model
public import EdgeOrders.Deficit
public import EdgeOrders.Clique
public import EdgeOrders.Maximal
public import EdgeOrders.Prefix
public import EdgeOrders.Lines
public import EdgeOrders.GridDeficit
public import EdgeOrders.SiteMatrix
public import EdgeOrders.InnerContact
public import EdgeOrders.LastRank
public import EdgeOrders.Factorial
public import EdgeOrders.LayoutCount
public import EdgeOrders.CliqueGain
public import EdgeOrders.CliqueProfiles
public import EdgeOrders.RootProfiles
public import EdgeOrders.Growing
public import EdgeOrders.ConnectedClique
public import EdgeOrders.Points

public section
open Finset
open EdgeOrders
open scoped Classical

namespace EdgeOrdersChallenge

theorem tangent (x z : ℝ) (hx : x < 1) (hz : z < 1) :
    -Real.log (1-z) + (x-z)/(1-z) ≤ -Real.log (1-x) := by
  exact EdgeOrders.tangent x z hx hz

theorem logAverage {V : Type} [Fintype V] (r x : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hx : ∀ i, 0 < x i) (ha : 0 < ∑ i, r i * x i) :
    ∑ i, r i * Real.log (x i) ≤ Real.log (∑ i, r i * x i) := by
  exact EdgeOrders.logAverage r x hr hs hx ha

theorem expansion (p z x y : ℝ) :
    (1-p-z)*(p+x)*(p+y) =
      (1-p)*p^2 + ((1-p)*p*(x+y)-z*p^2)
        + (1-p)*x*y - p*z*(x+y) - z*x*y := by
  exact EdgeOrders.expansion p z x y

theorem absorption (R C L a : ℝ)
    (h : R^2 ≤ C*L + C*L*a*R^2) (ha : C*L*a ≤ 1/2) :
    R^2 ≤ 2*C*L := by
  exact EdgeOrders.absorption R C L a h ha

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  exact EdgeOrders.difference σ τ w F hs ht

theorem cross (k11 k12 k21 k22 u v w : ℝ) :
    let h := k11 + u + v + w
    let h₁ := k21 + v + w
    let h₂ := k12 + u + w
    let h₃ := k22 + w
    h - h₁ - h₂ + h₃ = k11 - k12 - k21 + k22 := by
  exact EdgeOrders.cross k11 k12 k21 k22 u v w

theorem constantMatch (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    let m := n*d/2
    let a := (d-1)/m
    let W := m*(d-1)
    d^2/(12*n) - a^2*W/24 = (3*d^2-3*d+1)/(12*n*d) := by
  exact EdgeOrders.constantMatch n d hn hd

theorem success {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hq : mass q univ = 1) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ := by
  exact EdgeOrders.success p q c hq h

theorem restart {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x)
    (A : Finset V) : |mass p A / mass p univ - mass q A| ≤ 1-c := by
  exact EdgeOrders.restart p q c hc hq hp hn h A

variable {V : Type} [LinearOrder V] [Fintype V]

theorem pairPartition (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    available G S + blocked G S = pairCount S.card := by
  exact EdgeOrders.pairPartition G S hg hs

theorem remainingLower (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    (S.card : ℝ) ≤ available G S := by
  exact EdgeOrders.remainingLower G S hg hs

theorem finishBounds (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    0 < finish G S ∧ finish G S ≤ 1 := by
  exact EdgeOrders.finishBounds G S hg hs

theorem cliqueCompletion (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (hc : saturated G S) : finish G S = 1 := by
  exact EdgeOrders.cliqueCompletion G S hg hs hc

theorem terminal (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    likelihood G S * degreeWeight (degree S) =
      (Nat.factorial (2 * S.card) : ℝ) / 2^S.card * finish G S := by
  exact EdgeOrders.terminal G S hg hs

theorem fullOrder (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    finish G G =
      (Nat.factorial d : ℝ) ^ Fintype.card V / pairings G.card *
        (likelihood G G / (Nat.factorial G.card : ℝ)) := by
  exact EdgeOrders.fullOrder G d hg hr

theorem successfulMass (T : Finset (Finset (V × V))) (d : ℕ)
    (h : ∀ G ∈ T, simple G ∧ regular G d) :
    (∑ G ∈ T, finish G G) ≤ 1 := by
  exact EdgeOrders.successfulMass T d h

theorem samplerRestart (T : Finset (Finset (V × V))) (d : ℕ) (c : ℝ)
    (ht : T.Nonempty) (hc : 0 < c) (h : ∀ G ∈ T, simple G ∧ regular G d)
    (hl : ∀ G ∈ T, c ≤ (T.card : ℝ) * finish G G)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    c ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤ 1 - c := by
  exact EdgeOrders.samplerRestart T d c ht hc h hl B hb

theorem centeredCount (G S : Finset (V × V)) (d : ℕ) (p : ℝ) (hg : simple G)
    (hr : regular G d) (hs : S ⊆ G) (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    let y := residual S p
    let l := (d : ℝ) - 1
    blocked G S = (G.card : ℝ) * (l*p^2 + (1-p)*l^2*p^2) +
      (1-2*l*p) * adjacent G y + (1-p) * (∑ e ∈ G, outer G y e) -
      ∑ e ∈ G, y e * outer G y e := by
  exact EdgeOrders.centeredCount G S d p hg hr hs hp

theorem neighborhood (G S : Finset (V × V)) (r : ℕ) (hg : simple G) (hs : S ⊆ G)
    (hne : S.Nonempty) (h : available G S ≤ (S.card : ℝ) * r) :
    ∃ v, outside G S v ≤ r := by
  exact EdgeOrders.neighborhood G S r hg hs hne h

theorem degreeBound (T : Finset (Finset (V × V))) (j : V → ℕ) (q : ℕ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q ∧ degree G = j) :
    (T.card : ℝ) * degreeWeight j ≤ pairings q := by
  exact EdgeOrders.degreeBound T j q h

theorem generating (T : Finset (Finset (V × V))) (q : ℕ) (z : V → ℝ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q) (hz : ∀ v, 0 < z v) :
    (∑ G ∈ T, (∏ v, z v ^ degree G v) / degreeWeight (degree G)) ≤
      pairings q * ∏ v, degreeSeries q (z v) := by
  exact EdgeOrders.generating T q z h hz

theorem terminalBound (G : Finset (V × V)) (T : Finset (Finset (V × V)))
    (q d r : ℕ) (a z : ℝ) (hg : simple G) (hr : regular G d)
    (hn : 0 < q) (ha : 0 < a) (haz : a ≤ z)
    (h : ∀ S ∈ T, S ⊆ G ∧ S.card = q ∧ available G S ≤ (q : ℝ) * r) :
    (∑ S ∈ T, likelihood G S) ≤
      (Nat.factorial (2*q) : ℝ) / 2^q *
      ((Fintype.card V : ℝ) * pairings q * (z / a)^r / z^(2*q) *
        degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1))) := by
  exact EdgeOrders.terminalBound G T q d r a z hg hr hn ha haz h

omit [Fintype V] in
theorem interactionSize (G : Finset (V × V)) (d : ℕ) (hr : regular G d) (e : V × V) :
    (interaction G e).card ≤ 2*d*(d+1) := by
  exact EdgeOrders.interactionSize G d hr e

theorem contactCount (B S : Finset (V × V)) (hs : simple S) :
    (∑ e ∈ S, ∑ f ∈ S, contact B e f) =
    2 * ((∑ v, (degree S v : ℝ) * ((degree S v : ℝ)-1) / 2) + ∑ g ∈ B, ways S g) +
      2 * S.card := by
  exact EdgeOrders.contactCount B S hs

theorem interactionStar (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    blocked G S ≤ 2 * ∑ e ∈ S, ((interaction G e ∩ S.erase e).card : ℝ) := by
  exact EdgeOrders.interactionStar G S hg hs

theorem interactionCost (G S T : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (ht : T ⊆ G) (hc : S.card = T.card) :
    blocked G S - blocked G T ≤
      4 * ∑ e ∈ S \ T, ((interaction G e ∩ S).card : ℝ) +
        ∑ e ∈ T \ S, ways S e := by
  exact EdgeOrders.interactionCost G S T hg hs ht hc

theorem chargeBudget (G S : Finset (V × V)) (d : ℕ) (hr : regular G d) (hs : S ⊆ G) :
    (∑ e ∈ G \ S, ways S e) ≤ blocked G S ∧ ∀ e, ways S e ≤ (d : ℝ)^2 := by
  exact EdgeOrders.chargeBudget G S d hr hs

theorem terminalAverage {E : Type} [DecidableEq E] (G : Finset E) (m q : ℕ) (hq : q ≤ m)
    (w : Finset E → ℝ) (W : (Fin m ≃ ↥G) → ℝ) (he : exterior q W) :
    (q.factorial : ℝ) * (∑ π, W π * ∏ t ∈ Ioc 0 q, w (residualSet π t)) =
      ∑ π, W π * orderSum (fun S _ => w S) (residualSet π q) := by
  exact EdgeOrders.terminalAverage G m q hq w W he

theorem orderRanks {E : Type} [DecidableEq E] (G : Finset E) (m : ℕ)
    (hm : G.card = m) (w : Finset E → ℝ) :
    orderSum (fun S _ => w S) G =
      ∑ π : Fin m ≃ ↥G, ∏ t ∈ Ioc 0 m, w (residualSet π t) := by
  exact EdgeOrders.orderRanks G m hm w

theorem likelihoodOrders (G : Finset (V × V)) (m : ℕ) (hg : simple G) (hm : G.card = m) :
    likelihood G G =
      ∑ π : Fin m ≃ ↥G, Real.exp (∑ t ∈ Ioc 0 m,
        -Real.log (1 - siteDeficit G ((ranks m t).map π.toEmbedding) / pairCount t)) := by
  exact EdgeOrders.likelihoodOrders G m hg hm

theorem graphModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    controlled (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G) := by
  exact EdgeOrders.graphModel G d hg hr

theorem livePair {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f : E) (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f) =
      (t:ℝ) * ((t:ℝ)-1) / ((G.card:ℝ)*(G.card-1:ℝ)) := by
  exact EdgeOrders.livePair G t ht e f he hf hne

theorem liveTriple {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f g : E) (he : e ∈ G) (hf : f ∈ G) (hg : g ∈ G) (hne : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f * (1-live π t g)) =
      (t:ℝ) * ((t:ℝ)-1) * (G.card-t:ℝ) /
        ((G.card:ℝ)*(G.card-1:ℝ)*(G.card-2:ℝ)) := by
  exact EdgeOrders.liveTriple G t ht e f g he hf hg hne heg hfg

theorem uniformDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) :
    orderMean (fun π : Fin G.card ≃ ↥G => blocked G (residualSet π t)) =
      deficitMean G.card d t := by
  exact EdgeOrders.uniformDeficit G d t hg hr hm ht

theorem centeredDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) (π : Fin G.card ≃ ↥G) :
    blocked G (residualSet π t) - deficitMean G.card d t =
      (1-2*((d:ℝ)-1)*((t:ℝ)/G.card))*fluctuation (pairStat G t) π +
      (1-(t:ℝ)/G.card)*fluctuation (outerStat G t) π - fluctuation (tripleStat G t) π := by
  exact EdgeOrders.centeredDeficit G d t hg hr hm ht π

theorem fiberCard {E : Type} [DecidableEq E] (G I : Finset E) (hi : I ⊆ G) :
    (fiber G I).card = I.card.factorial * (G.card-I.card).factorial := by
  exact EdgeOrders.fiberCard G I hi

theorem extendFiber {E : Type} [DecidableEq E] (G I : Finset E) (t : ℕ)
    (hq : I.card ≤ t) (ht : t < G.card) (f : Finset E → ℝ) :
    (G.card-t:ℝ) * conditioned G I (fun π => f (residualSet π (t+1))) =
      conditioned G I (fun π => ∑ e ∈ G \ residualSet π t,
        f (insert e (residualSet π t))) := by
  exact EdgeOrders.extendFiber G I t hq ht f

theorem loopStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (loopCount (insert e S) - loopCount S)) =
      2*S.card*((d:ℝ)-1) - 2*loopCount S := by
  exact EdgeOrders.loopStep G S d hg hr hs

theorem deficitStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (blocked G (insert e S) - blocked G S)) =
      d*(2*S.card*((d:ℝ)-1) - 2*loopCount S) - 3*(blocked G S - loopCount S) := by
  exact EdgeOrders.deficitStep G S d hg hr hs

theorem conditionalLoops (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+2 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => loopCount (residualSet π t)) =
      loopMean G.card d t + survival G.card I.card t 2 *
        (loopCount I - loopMean G.card d I.card) := by
  exact EdgeOrders.conditionalLoops G I d t hg hr hi hc hq ht

theorem conditionalDeficit (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+3 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => blocked G (residualSet π t)) = forcedMean G I d t := by
  exact EdgeOrders.conditionalDeficit G I d t hg hr hi hc hq ht

theorem cliqueLower (G : Finset (V × V)) (d q : ℕ) (hg : simple G) (hr : regular G d)
    (hc : q+3 ≤ G.card) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ G ∧ I.card = q ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      ((Nat.factorial (2*q) : ℝ) / (2^q * G.card.descFactorial q)) *
      (∑ I ∈ A, forcedProduct G I d / degreeWeight (degree I)) ≤ finish G G := by
  exact EdgeOrders.cliqueLower G d q hg hr hc A ha

theorem boundaryAverage {E : Type} [DecidableEq E] (G I : Finset E) (e : E)
    (hi : I ⊆ G) (he : e ∈ G \ I) (w : Finset E → ℝ) :
    ((I.card+1).factorial : ℝ) *
      (∑ π ∈ boundary G I e, ∏ t ∈ Ioc 0 G.card, w (residualSet π t)) =
    (∑ π ∈ fiber G (insert e I), ∏ t ∈ Ioc I.card G.card, w (residualSet π t)) *
      orderSum (fun S _ => w S) I := by
  exact EdgeOrders.boundaryAverage G I e hi he w

theorem maximalLower (G Q : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hq : Q ⊆ G) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ Q ∧ I.card+4 ≤ G.card ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      (∑ I ∈ A, (Nat.factorial (2*I.card) : ℝ) /
        (2^I.card * G.card.descFactorial (I.card+1) * degreeWeight (degree I)) *
          ∑ e ∈ G \ Q, boundaryProduct G (insert e I) d) ≤ finish G G := by
  exact EdgeOrders.maximalLower G Q d hg hr hq A ha

theorem avoidanceBounds (m q t : ℕ) (hq : q ≤ t) (ht : t ≤ m) (hm : q+3 ≤ m) :
    0 ≤ survival m q t 3 ∧ survival m q t 3 ≤ 1 ∧
    1 - survival m q t 3 ≤ 3 * (t:ℝ) / m ∧
    0 ≤ survival m q t 2 - survival m q t 3 ∧
    survival m q t 2 - survival m q t 3 ≤ (t:ℝ) / m := by
  exact EdgeOrders.avoidanceBounds m q t hq ht hm

theorem ratioBounds (m d q t : ℕ) (hd : 1 ≤ d) (hm : 4 ≤ m) (hs : d^2 ≤ m)
    (hq : 1 ≤ q) (hqt : q ≤ t) (ht : t ≤ m) :
    0 ≤ meanRatio m d t ∧ meanRatio m d t ≤ ((d:ℝ)-1)*d/(2*(m-1:ℝ)) ∧
    meanRatio m d q - meanRatio m d t ≤ 2 * (t:ℝ) / m := by
  exact EdgeOrders.ratioBounds m d q t hd hm hs hq hqt ht

theorem prefixEstimate (G I : Finset (V × V)) (d t : ℕ) (hg : simple G)
    (hi : I ⊆ G) (hd : 2 ≤ d) (hs : d^2 ≤ G.card)
    (hq : 1 ≤ I.card) (hc : I.card+3 ≤ G.card) (hqt : I.card ≤ t) (ht : t ≤ G.card) :
    pairCount t - forcedMean G I d t ≤
      (pairCount t - pairCount I.card) * (1 - meanRatio G.card d t) + available G I +
        (5 * pairCount I.card + 2 * d * loopCount I) * (t:ℝ) / G.card := by
  exact EdgeOrders.prefixEstimate G I d t hg hi hd hs hq hc hqt ht

theorem boundaryPairs (G I : Finset (V × V)) (e : V × V)
    (hg : simple G) (hi : I ⊆ G) (hc : saturated G I) (he : e ∈ G \ I)
    (hz : ways I e = 0) :
    available G (insert e I) ≤ pairCount (I.card+1) - pairCount I.card +
      ∑ f ∈ I, ways I f := by
  exact EdgeOrders.boundaryPairs G I e hg hi hc he hz

theorem singularFactor (q m : ℕ) (h : q ≤ m) :
    singularProduct q m =
      ((2*q).choose q : ℝ) * (m.factorial : ℝ)^2 /
        ((m-q).factorial * ((m+q).factorial : ℝ)) ∧
    singularProduct q m ≤ (4:ℝ)^q := by
  exact EdgeOrders.singularFactor q m h
omit [Fintype V] in
theorem lineModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    ((∀ u, (lineSites G u).card = 2*(d-1)) ∧ (∀ u, u ∉ lineSites G u) ∧
      (∀ u i, i ∈ lineSites G u ↔ u ∈ lineSites G i)) ∧
    ∀ u, (leftSites G u).card = d-1 ∧ (rightSites G u).card = d-1 ∧
      Disjoint (leftSites G u) (rightSites G u) ∧ lineSites G u = leftSites G u ∪ rightSites G u ∧
      ∀ i ∈ leftSites G u, (∑ j ∈ rightSites G u, if j ∈ lineSites G i then (1:ℝ) else 0) ≤ 1 := by
  exact EdgeOrders.lineModel G d hg hr

theorem lineDeficit (G : Finset (V × V)) (t : ℕ) (hg : simple G) (π : Fin G.card ≃ ↥G) :
    let X (i : ↥G) := live π t i.val
    (∑ i, X i * ∑ j ∈ lineSites G i, X j) / 2 +
      (∑ u, (1-X u) * (∑ i ∈ leftSites G u, X i) * ∑ j ∈ rightSites G u, X j) =
    blocked G (residualSet π t) := by
  exact EdgeOrders.lineDeficit G t hg π
theorem gridScale (n d m : ℕ) (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    0 < regularScale n d m ∧
    Real.log (regularScale n d m) =
      1/4 + m * Real.log (1-1/(n:ℝ)) +
        (∑ j ∈ range m, -Real.log (1-(2*(j:ℝ)+1)/(n*(n-1:ℝ)))) -
        n * (∑ i ∈ range d, -Real.log (1-(i:ℝ)/(n-1:ℝ))) := by
  exact EdgeOrders.gridScale n d m hd hs he

theorem gridDeficit (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    |Real.log (regularScale n d m) + meanLog m d + (d:ℝ)^2/(12*n)| ≤
      200 * ρ * (1 + ∑ t ∈ Ioc 0 m, 1/(t:ℝ)) + 10 * d * ρ^2 := by
  exact EdgeOrders.gridDeficit n d m hd hs he

theorem matchingScale (n m : ℕ) (hn : 2 ≤ n) (he : n = 2*m) :
    -1/(4*(n-1:ℝ)) ≤ Real.log (regularScale n 1 m) := by
  exact EdgeOrders.matchingScale n m hn he

omit [Fintype V] in
theorem siteMatrix (G : Finset (V × V)) :
    (∀ i j, j ∈ siteH G i ↔ i ∈ siteH G j) ∧
    ∀ i j, (univ.filter (fun g => i ∈ leftSites G g ∧ j ∈ rightSites G g)).card ≤
      if j ∈ siteH G i then 4 else 0 := by
  exact EdgeOrders.siteMatrix G

theorem subsetAverage {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (g : Finset ↥G → ℝ) :
    orderMean (fun π : Fin G.card ≃ ↥G => g ((ranks G.card t).map π.toEmbedding)) =
      (∑ S ∈ powersetCard t univ, g S) / (G.card.choose t : ℝ) := by
  exact EdgeOrders.subsetAverage G t ht g

theorem independentDeficit (n d m t : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) :
    let p := (t:ℝ)/m
    let ℓ := (d:ℝ)-1
    |(m*ℓ*p^2 + m*(1-p)*ℓ^2*p^2)/pairCount t - meanRatio m d t| ≤
      9*((d:ℝ)/(n-1:ℝ))/t := by
  exact EdgeOrders.independentDeficit n d m t hd hs he ht

theorem innerCharge (G : Finset (V × V)) (hg : simple G)
    (S T I : Finset ↥G) (hi : I ⊆ S) (ht : S \ I ⊆ T) :
    siteDeficit G S - siteDeficit G T ≤ pairCount I.card +
      4 * (∑ e ∈ I, ((siteH G e ∩ T).card : ℝ)) +
        ∑ e ∈ T \ S, siteCharge G S e := by
  exact EdgeOrders.innerCharge G hg S T I hi ht

theorem endContribution (G : Finset (V × V)) (d q : ℕ) (L a z Z : ℝ)
    (hg : simple G) (hr : regular G d) (hq : q ∈ Ioc 0 G.card)
    (ha : 0 < a) (haz : a ≤ z) (hZ : 0 ≤ Z)
    (h : ∀ I : Finset ↥G, I.card = q →
      (∑ π ∈ univ.filter (fun π : Fin G.card ≃ ↥G => (ranks G.card q).map π.toEmbedding = I),
        cappedWeight G q L π) ≤ q.factorial*Z) :
    (∑ π : Fin G.card ≃ ↥G, if L < pathLog G π q ∧ capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0) ≤
      Z * terminalCost (Fintype.card V) d q L a z := by
  exact EdgeOrders.endContribution G d q L a z Z hg hr hq ha haz hZ h

theorem factorialWindow (q : ℕ) (hq : 0 < q) :
    let A := (q:ℝ)*Real.log q - q + 1
    A ≤ Real.log (q.factorial:ℝ) ∧ Real.log (q.factorial:ℝ) ≤ A + Real.log q := by
  exact EdgeOrders.factorialWindow q hq

theorem terminalLog (n d m q : ℕ) (L a z : ℝ)
    (hd : 1 ≤ d) (he : n*d = 2*m) (hn : d < n) (hq : 0 < q) (ha : 0 < a) (haz : a ≤ z) :
    let θ := 2*(q:ℝ)/d
    let T := terminalCost n d q L a z
    0 < T ∧ Real.log T - q*Real.log m ≤
      q*(Real.log ((d:ℝ)^2/n)+3*Real.log θ-3-2*Real.log z) +
      d*Real.log (degreeSeries q z) +
      (1 + 2*Real.log (2*q) + Real.log n + spill q L*Real.log (z/a) +
        Real.log (degreeSeries q z) + n*Real.log (degreeSeries q a)) := by
  exact EdgeOrders.terminalLog n d m q L a z hd he hn hq ha haz

theorem weightedCount (j : V → ℕ) (q D : ℕ) (M η : ℝ)
    (hj : ∑ v, j v = 2*q) (hd : ∀ v, j v ≤ D)
    (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) (hη : 0 ≤ η) :
    let U := ∑ v, (j v:ℝ)^2
    let A := ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3)
    pairings q / degreeWeight j * Real.exp (-A/(2*M) - η * (U^2/(2*M))) ≤
      ∑ I ∈ realizations j, Real.exp (-η * ∑ e ∈ I, ways I e) := by
  exact EdgeOrders.weightedCount j q D M η hj hd hm hb hη

theorem cliqueFactor (m q : ℕ) (hq : 1 ≤ q) (hm : 2*q ≤ m) :
    Real.exp (cliqueRate m q - 4*(q:ℝ)^2/m) ≤
      (Nat.factorial (2*q):ℝ) * pairings q / (2^q * (m:ℝ)^q) * singularProduct q m := by
  exact EdgeOrders.cliqueFactor m q hq hm

theorem boundaryGain (G I : Finset (V × V)) (e : V × V) (n d m q : ℕ) (U : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (he : e ∈ G \ I) (hz : ways I e = 0) (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+4 ≤ m) (hu : ∑ v, (degree I v:ℝ)^2 ≤ U) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - boundaryLoss n d m q U -
      cliqueTilt n d q * ∑ e ∈ I, ways I e) ≤
        cliqueValue n d m q (boundaryProduct G (insert e I) d) := by
  exact EdgeOrders.boundaryGain G I e n d m q U hg hr hi hs he hz hn hm hd hh hq hp ht hc hu

theorem coarseGain (G I : Finset (V × V)) (n d m q : ℕ) (W : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+3 ≤ m) (hu : d * loopCount I ≤ 2*(q:ℝ)^2)
    (hw : 0 < W) (hw' : ∑ e ∈ I, ways I e ≤ W) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - coarseLoss m q W) ≤
      cliqueValue n d m q (forcedProduct G I d) := by
  exact EdgeOrders.coarseGain G I n d m q W hg hr hi hs hn hm hd hh hq hp ht hc hu hw hw'

theorem maximalProfiles (G : Finset (V × V)) (D : Finset V) (n d m : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (J : Finset (V → ℕ)) (hj : ∀ j ∈ J, profileOk m D j) :
    (∑ j ∈ J, Real.exp (profileRate n d m j) / degreeWeight j ^ 2) ≤
      2 * regularCount n d m * finish G G := by
  exact EdgeOrders.maximalProfiles G D n d m hg hr hs hc hn hm hd hh J hj

theorem constantProfile (G : Finset (V × V)) (D : Finset V) (n d m q k : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (hk : 1 ≤ k) (hk' : 8*k ≤ d) (hq : d*k = 2*q) :
    Real.exp (constantRate n d m q k) ≤ regularCount n d m * finish G G := by
  exact EdgeOrders.constantProfile G D n d m q k hg hr hs hc hn hm hd hh hk hk' hq

open Filter Topology in
theorem rootProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (K θ z : ℝ) (hK : 0 < K) (hθ : 0 < θ) (hz : 0 < z) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ j : Fin (n i) → ℕ,
      Even (∑ v, j v) → profileEnergy (d i) θ z j ≤ K*d i →
      (∀ D, localized D j → profileOk (m i) D j) ∧
      -3*(d i:ℝ)/2 * windowMin ((d i:ℝ)/Real.sqrt (n i)) z -
        z^2/(4*θ^2)*Real.log (d i) - B ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z ∧
      d i*(terminalSlope c θ z - ε) ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z := by
  exact EdgeOrders.rootProfiles n d m hn hd c hc hx K θ z hK hθ hz

open Filter Topology in
theorem growingProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      (2-ε) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by
  exact EdgeOrders.growingProfiles n d m hn hd hp hx

open Filter Topology in
theorem denseProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop) :
    ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      Real.exp (-64) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by
  exact EdgeOrders.denseProfiles n d m hn hd hp

theorem connectedClique (n d : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : Even (n*d)) :
    ∃ G : Finset (Fin n × Fin n), simple G ∧ regular G d ∧ robust G d ∧
      ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn G D := by
  exact EdgeOrders.connectedClique n d hd hs he

theorem targetDraw {P : Type} [DecidableEq P] (G S : Finset (V × V))
    (hg : simple G) (hs : S ⊆ G) (U : V → Finset P)
    (hu : ∀ v, (U v).card = degree S v) :
    draw G S.card (G \ S) U = finish G S := by
  exact EdgeOrders.targetDraw G S hg hs U hu

theorem oneRun (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    draw G (Fintype.card V * d / 2) ∅ (fun _ => (univ : Finset (Fin d))) = finish G G := by
  exact EdgeOrders.oneRun G d hg hr

theorem restartBound {W : Type} [Fintype W] (p q : W → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ ∧ ∀ B : Finset W, |mass p B / mass p univ - mass q B| ≤ 1-c := by
  exact EdgeOrders.restartBound p q c hc hq hp hn h

theorem retryLaw (a s : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    HasSum (fun k : ℕ => (1-s)^k * a) (a/s) := by
  exact EdgeOrders.retryLaw a s hs hu

end EdgeOrdersChallenge
