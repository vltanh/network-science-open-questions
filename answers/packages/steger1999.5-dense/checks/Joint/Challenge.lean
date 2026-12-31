module

public import EdgeOrders.Defs
public import RankTilt.Defs

/-!
# Joint sampler statements

The vertices of a labelled simple graph are Fin n. The regular targets have even n*d
and m edges, and their one-run masses sum to successMass. Independent restarts
give the conditional law. The likelihood flag is true for that law, false for one run.

The asymptotic input regularEnumeration is the regular case of the enumeration
formula of Liebenau and Wormald, arXiv:1702.08373v3, page 2. For sequences with n
tending to infinity, 1 ≤ d ≤ n - 2 and n*d even, the target count divided by
regularCount tends to one. The finite comparisons with regularCount use no enumeration hypothesis.
-/

@[expose] public section
set_option autoImplicit false
open Finset EdgeOrders RankTilt
open scoped Classical
noncomputable section

namespace RegularOrders

variable {V : Type} [LinearOrder V] [Fintype V]

def z (m d t : ℕ) : ℝ := deficitMean m d t / pairCount t

def pairFloor (m d n : ℕ) : ℝ :=
  (d.factorial : ℝ)^n / pairings m * Real.exp
    ((∑ t ∈ Ioc 0 m, -Real.log (1-z m d t)) + pairCorrection m (d-1))

theorem individualFloor (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : d^2 ≤ G.card) (hc : pairRegime G.card (2*(d-1)) (((d-1:ℕ):ℝ)/G.card)) :
    pairFloor G.card d (Fintype.card V) ≤ finish G G := by sorry

theorem lawFromPairs (T : Finset (Finset (V × V))) (m d : ℕ)
    (he : Fintype.card V * d = 2*m) (hm : 0 < m) (hd : 2 ≤ d)
    (hs : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) (ht : T.Nonempty)
    (h : ∀ G ∈ T, simple G ∧ regular G d)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    let c := (T.card : ℝ) * pairFloor m d (Fintype.card V)
    c ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤ 1-c := by sorry

open Filter Topology

/-- All labelled simple regular graphs on the fixed vertex set. -/
def targets (n d : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  univ.filter (fun G => simple G ∧ regular G d)

/-- Success probability in a single run. -/
def successMass (n d : ℕ) : ℝ := ∑ G ∈ targets n d, finish G G

/-- Largest absolute error over all events after restarting until success. -/
def variation (n d : ℕ) : ℝ :=
  (targets n d).powerset.sup' (powerset_nonempty _) fun B =>
    |(∑ G ∈ B, finish G G) / successMass n d - B.card / ((targets n d).card : ℝ)|

/-- The regular case of the enumeration formula of Liebenau and Wormald. -/
def regularEnumeration (n d m : ℕ → ℕ) : Prop :=
  Tendsto (fun k => ((targets (n k) (d k)).card : ℝ) / regularCount (n k) (d k) (m k))
    atTop (𝓝 1)

theorem finiteBulk (n d m : ℕ) (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hr : 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m) (ht : (targets n d).Nonempty) :
    let r := Real.exp (-bulkError n d m)
    let c := (targets n d).card / regularCount n d m * r
    (∀ G ∈ targets n d, r ≤ regularCount n d m * finish G G) ∧
      c ≤ successMass n d ∧ variation n d ≤ 1-c := by sorry

theorem bulkThroughScale (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (C : ℝ) (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      let c := Real.exp (-(1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε))
      let T := targets (n k) (d k)
      (∀ G ∈ T, c ≤ T.card * finish G G) ∧
        c ≤ successMass (n k) (d k) ∧ variation (n k) (d k) ≤ 1-c := by sorry

theorem totalVariation (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (hs : Tendsto (fun k => (d k:ℝ)^3/(n k:ℝ)^2) atTop (𝓝 0))
    (hw : regularEnumeration n d m) :
    Tendsto (fun k => successMass (n k) (d k)) atTop (𝓝 1) ∧
      Tendsto (fun k => variation (n k) (d k)) atTop (𝓝 0) := by sorry

/-- Reference-scale smooth mass of a regular target. -/
def smoothMass {n : ℕ} (G : Finset (Fin n × Fin n)) (d k : ℕ) : ℝ :=
  regularScale n d G.card * orderMean (fun π : Fin G.card ≃ ↥G =>
    Real.exp (orderGain G.card k (ranks G.card) (siteDeficit G) π))

def gridLoss (n d m : ℕ) : ℝ :=
  let ρ := (d:ℝ)/(n-1:ℝ)
  200*ρ*(1+harmonicTail m 0)+10*d*ρ^2

theorem graphSmooth {n d k r h : ℕ} {G : Finset (Fin n × Fin n)}
    {c u E : ℝ} (hd : 2 ≤ d) (hs : 2*d ≤ n)
    (hg : simple G) (hr : regular G d)
    (hx : smoothRegime G.card (d-1) (2*d*(d+1)) k r h c u E) :
    let S := smoothMass G d k
    let δ := gridLoss n d G.card
    S ≤ regularCount n d G.card * finish G G ∧
      -(d:ℝ)^2/(12*n)-δ-4*k ≤ Real.log S ∧
      Real.log S ≤ -(d:ℝ)^2/(12*n)+δ+
        smoothCorrection G.card (d-1) (2*d*(d+1)) k r h ((d:ℝ)/(n-1:ℝ)) c u E := by sorry

theorem graphSmoothFloor {n d : ℕ} {G : Finset (Fin n × Fin n)}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (hx : 200*((d:ℝ)-1)^2 * harmonicTail G.card 0 ≤ G.card) :
    -bulkError n d G.card ≤ Real.log (smoothMass G d 0) := by sorry

/-- Numerical hypotheses for terminal rank removal and the generating parameters. -/
def tailCondition (m d k j : ℕ) (L α γ δ τ : ℝ) (a b : ℕ → ℝ) : Prop :=
  let D := 2*d*(d+1)
  0 < m ∧ j ≤ m ∧ sparse m k D ∧ 1 ≤ L ∧ α ∈ Set.Ioc (0:ℝ) (1/2) ∧
  ∀ q ∈ Ioc j (min (4*D) m),
    moveRegime m D k q L α γ δ τ ∧ 0 < a q ∧ a q ≤ b q

/-- Upper multiplicative correction from the smooth law to the exact likelihood. -/
def pointPenalty (n d m k j : ℕ) (L α γ δ τ : ℝ) (a b : ℕ → ℝ) : ℝ :=
  let D := 2*d*(d+1)
  shortCost m D k j L α +
    ∑ q ∈ Ioc j (min (4*D) m),
      moveCost m D k q L α γ δ τ * terminalCost n d q L (a q) (b q)

theorem graphPenalty {n d k j : ℕ} {G : Finset (Fin n × Fin n)}
    {L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (hd : 1 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (h : tailCondition G.card d k j L α γ δ τ a b) :
    regularCount n d G.card * finish G G ≤
      smoothMass G d k * pointPenalty n d G.card k j L α γ δ τ a b := by sorry

theorem graphUpper {n d k r h j : ℕ} {G : Finset (Fin n × Fin n)}
    {c u E L α γ δ τ : ℝ} {a b : ℕ → ℝ}
    (hd : 2 ≤ d) (hs : 2*d ≤ n) (hg : simple G) (hr : regular G d)
    (hx : smoothRegime G.card (d-1) (2*d*(d+1)) k r h c u E)
    (hy : tailCondition G.card d k j L α γ δ τ a b) :
    regularCount n d G.card * finish G G ≤
      Real.exp (-(d:ℝ)^2/(12*n)+gridLoss n d G.card+
        smoothCorrection G.card (d-1) (2*d*(d+1)) k r h ((d:ℝ)/(n-1:ℝ)) c u E) *
      pointPenalty n d G.card k j L α γ δ τ a b := by sorry

/-- Candidate generating parameters over all terminal sizes. -/
def admissible (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → 0 < f q ∧ f q ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)

/-- Finite envelope at a chosen generating parameter. -/
def envelope (n d m k j : ℕ) (s : ℝ) (f : ℕ → ℝ) : ℝ :=
  let D := 2*d*(d+1)
  shortCost m D k j (3*s) (1/s^5) +
    ∑ q ∈ Ioc j (min (4*D) m), Real.exp
      (3*s*k+q*(Real.log ((d:ℝ)^2/n)+rate (2*(q:ℝ)/d) (f q)+100/s))

theorem pointEnvelope {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (f : ℕ → ℝ) (hf : admissible d f) :
    pointPenalty n d m k j (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
      (fun q => outerParameter n d (f q)) f ≤ envelope n d m k j s f := by sorry

theorem rootUpper {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) (f : ℕ → ℝ) (hf : admissible d f)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (10*bulkError n d m+10/s) * envelope n d m k j s f := by sorry

theorem farUpper {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2) (f : ℕ → ℝ) (hf : admissible d f)
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (b^20+y^8*((d:ℝ)^2/n)) * envelope n d m k j s f := by sorry

theorem finiteSubcritical {n d m k j : ℕ} {s y b u : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s)
    (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hx : Real.log ((d:ℝ)^2/n) + 102/s ≤ 2*Real.log (multiplier u))
    (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    regularCount n d m * finish G G ≤
      Real.exp (10*bulkError n d m+10/s) * (1+4/s) := by sorry

theorem relativeUniform (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (u c : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hpos : 0 < c) (hlt : c < multiplier u)
    (hs : ∀ᶠ i in atTop, (d i:ℝ) ≤ c*Real.sqrt (n i))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      |w-1| ≤ ε ∧ |w/successMass (n i) (d i)-1| ≤ ε := by sorry

theorem rootExtremeUpper (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let B := Real.exp ((extremeRate c + ε)*d i)
      w ≤ B ∧ w/successMass (n i) (d i) ≤ B := by sorry

theorem growingExtremeUpper (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, n i ≤ d i ^ 2)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let B := Real.exp ((2+ε)*largeRate (n i) (d i))
      w ≤ B ∧ w/successMass (n i) (d i) ≤ B := by sorry

theorem windowLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (z : ℝ) (hz : 0 < z) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      let c' := (d i:ℝ)/Real.sqrt (n i)
      Real.exp (d i*(Real.log (series 0 z) - 3/2*windowMin c' z) -
        z^2/(4*degreeMean z^2)*Real.log (d i) - B) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by sorry

theorem criticalLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (u : ℝ) (hu : 0 < u)
    (hcrit : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (degreeMean u *
        (d i - multiplier u*Real.sqrt (n i) - multiplier u^2*Real.log (d i)) - B) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by sorry

theorem rootExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp ((extremeRate c - ε)*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by sorry

theorem growingExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp ((2-ε)*largeRate (n i) (d i)) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by sorry

theorem denseExtremeLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
      ∀ D : Finset (Fin (n i)), D.card = d i → cliqueOn G D →
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (Real.exp (-64)*largeRate (n i) (d i) - 1) ≤ w ∧
      w ≤ w/successMass (n i) (d i) := by sorry

/-- Probability of a target divided by its uniform probability. The flag
selects independent restarts, or the mass in a single run. -/
def likelihood (n d : ℕ) (retry : Bool) (G : Finset (Fin n × Fin n)) : ℝ :=
  let w := ((targets n d).card:ℝ)*finish G G
  if retry then w/successMass n d else w

/-- Largest likelihood over the family of regular graphs. -/
def maximumLikelihood (n d : ℕ) (retry : Bool) : ℝ :=
  sSup (likelihood n d retry '' (targets n d : Set (Finset (Fin n × Fin n))))

theorem rootMaximum (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (retry : Bool) :
    Tendsto (fun i => Real.log (maximumLikelihood (n i) (d i) retry)/d i)
      atTop (𝓝 (extremeRate c)) := by sorry

theorem growingMaximum (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) (retry : Bool) :
    Tendsto (fun i => Real.log (maximumLikelihood (n i) (d i) retry)/largeRate (n i) (d i))
      atTop (𝓝 2) := by sorry

theorem rootClique (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (retry : Bool)
    (G : ∀ i, Finset (Fin (n i) × Fin (n i)))
    (hG : ∀ᶠ i in atTop, G i ∈ targets (n i) (d i) ∧
      ∃ D : Finset (Fin (n i)), D.card = d i ∧ cliqueOn (G i) D) :
    Tendsto (fun i => Real.log (likelihood (n i) (d i) retry (G i))/d i)
      atTop (𝓝 (extremeRate c)) := by sorry

theorem growingClique (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hw : regularEnumeration n d m) (retry : Bool)
    (G : ∀ i, Finset (Fin (n i) × Fin (n i)))
    (hG : ∀ᶠ i in atTop, G i ∈ targets (n i) (d i) ∧
      ∃ D : Finset (Fin (n i)), D.card = d i ∧ cliqueOn (G i) D) :
    Tendsto (fun i => Real.log (likelihood (n i) (d i) retry (G i))/largeRate (n i) (d i))
      atTop (𝓝 2) := by sorry

theorem criticalTargets (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (u : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 (multiplier u)))
    (hs : Tendsto (fun i => (d i:ℝ) - multiplier u * Real.sqrt (n i) -
      multiplier u^2*Real.log (d i)) atTop atTop)
    (hw : regularEnumeration n d m) :
    ∀ B : ℝ, ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      B ≤ w ∧ w ≤ w/successMass (n i) (d i) := by sorry

theorem supercriticalTargets (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (u c : ℝ) (hu : 0 < u) (hc : 3*degreeMean u = 2*Real.log (series 0 u))
    (hlt : multiplier u < c)
    (hs : ∀ᶠ i in atTop, c*Real.sqrt (n i) ≤ (d i:ℝ))
    (hw : regularEnumeration n d m) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∃ G ∈ targets (n i) (d i), robust G (d i) ∧
      let w := ((targets (n i) (d i)).card:ℝ)*finish G G
      Real.exp (δ*d i) ≤ w ∧ w ≤ w/successMass (n i) (d i) := by sorry

/-- Threshold for the likelihood of an individual graph after restarting. -/
def tolerance (n d : ℕ) : ℝ := Real.sqrt (variation n d) + 1/((n:ℝ)+1)

/-- The graphs whose relative error exceeds the tolerance. -/
def exceptional (n d : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (targets n d).filter (fun G => tolerance n d < |likelihood n d true G - 1|)

theorem samplerProbability (n d : ℕ) (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d) :
    let a := draw G (n*d/2) ∅ (fun _ => (univ : Finset (Fin d)))
    let s := successMass n d
    a = finish G G ∧ 0 < s ∧ s ≤ 1 ∧ HasSum (fun k : ℕ => (1-s)^k * a) (finish G G / s) := by sorry

theorem exactMatching (n m : ℕ) (he : n = 2*m) :
    successMass n 1 = 1 ∧ ∀ G ∈ targets n 1, ((targets n 1).card:ℝ)*finish G G = 1 := by sorry

theorem finitePairFloor (n d : ℕ) (G : Finset (Fin n × Fin n)) (hG : G ∈ targets n d)
    (hd : 2 ≤ d) (hn : 0 < n)
    (hs : 200*((d:ℝ)-1)^2 * harmonicTail G.card 0 ≤ G.card) :
    pairFloor G.card d n ≤ finish G G := by sorry

theorem relativeEvents (n d : ℕ) (ε : ℝ) :
    (∀ G ∈ targets n d, |likelihood n d true G - 1| ≤ ε) ↔
    ∀ B ⊆ targets n d, B.Nonempty →
      |(∑ G ∈ B, finish G G) / successMass n d /
        (B.card / ((targets n d).card:ℝ)) - 1| ≤ ε := by sorry

theorem exceptionalBound (n d : ℕ) (ht : (targets n d).Nonempty) :
    let N := ((targets n d).card:ℝ)
    let B := exceptional n d
    let h := tolerance n d
    (B.card:ℝ)/N ≤ 2*h ∧
      (∑ G ∈ B, finish G G)/successMass n d ≤ 2*h+variation n d ∧
      ∀ G ∈ targets n d, G ∉ B → |likelihood n d true G - 1| ≤ h := by sorry

theorem typicalRatios (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hs : Tendsto (fun i => (d i:ℝ)^3/(n i:ℝ)^2) atTop (𝓝 0))
    (hw : regularEnumeration n d m) :
    Tendsto (fun i => tolerance (n i) (d i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ((exceptional (n i) (d i)).card:ℝ) /
      ((targets (n i) (d i)).card:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (∑ G ∈ exceptional (n i) (d i), finish G G) /
      successMass (n i) (d i)) atTop (𝓝 0) := by sorry

theorem feasibleLaw (n d : ℕ) (hd : 1 ≤ d) (hn : d < n) (he : Even (n*d)) :
    (targets n d).Nonempty ∧ 0 < successMass n d ∧ successMass n d ≤ 1 ∧
      ∑ G ∈ targets n d, finish G G / successMass n d = 1 := by sorry

end RegularOrders
