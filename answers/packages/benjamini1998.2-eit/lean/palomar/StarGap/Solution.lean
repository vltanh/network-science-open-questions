module

public import StarGap.Gap
public import StarGap.Three
public import StarGap.Quantitative
public import StarGap.Contacts
public import StarGap.Cycle

public section
open Finset
open StarGap MeasureTheory
open scoped Classical

namespace StarGapChallenge

/-- Thin a crossing to a trace of pairs without adding an incidence. -/
theorem thinTrace {B V : Type} [Fintype B] (U X : B → Finset V) (A Z : V → Prop)
    (h : crosses A Z X) (hx : ∀ b, X b ⊆ U b) :
    ∃ P, trace U A Z P ∧ ∀ b, P b ⊆ X b := by
  exact @StarGap.thinTrace B V _ U X A Z h hx

/-- A path of infinite range from the root crosses every finite interior. -/
theorem pathCrosses {G : Type} [AddCommGroup G] (N Λ : Finset G)
    (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (x : ℕ → G) (hx : escapes N x) :
    crosses (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) (observed N Λ C x) := by
  exact @StarGap.pathCrosses G _ N Λ hsym C hc hflip x hx

/-- The critical bond probability is strictly below every attainable intersection
rate, with a uniform gap. The coloring identifies the root component of the cover. -/
theorem criticalGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (hp : 0 < pBond N) (hp' : pBond N < 1) :
    pBond N < pEIT N := by
  exact @StarGap.criticalGap G _ N hN hsym C hc hflip hp hp'

/-- Strict separation on the nearest-neighbor integer lattice, given
nontriviality of its bond threshold. -/
theorem latticeGap (d : ℕ) (hd : 2 ≤ d)
    (hp : 0 < pBond (latticeSteps d)) (hp' : pBond (latticeSteps d) < 1) :
    pBond (latticeSteps d) < pEIT (latticeSteps d) := by
  exact @StarGap.latticeGap d hd hp hp'

/-- Thinning the t-product law to the r-product law bounds the cost of an
increase in the independent parameter when pairs witness the event. -/
theorem pairIncrease {V : Type} (U : Finset V) (P : Finset V → Prop)
    (hp : increasing P)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (ht : t < 1) :
    eventMass U.powerset (atom U t) P - eventMass U.powerset (atom U r) P ≤
      2 * t * (t-r) * pairCount U P := by
  exact @StarGap.pairIncrease V U P hp he r t hr hrt ht

/-- Bound the probability cost of forcing at most two prescribed ports. -/
theorem localRepair {V : Type} (U H : Finset V) (hH : #H ≤ 2)
    (w : Finset V → ℝ) (r c L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hl : 0 < L)
    (hw : ∀ S ∈ U.powerset, c * L * atom U r S ≤ w S ∧ w S ≤ L * atom U r S)
    (A Z : Finset V → Prop)
    (ha : ∀ S ∈ U.powerset, A S → ∃ T ∈ U.powerset, Z T ∧ S ⊆ T ∧ T ⊆ S ∪ H) :
    c * r^2 * eventMass U.powerset w A ≤ eventMass U.powerset w Z := by
  exact @StarGap.localRepair V U H hH w r c L hr hr' hc hl hw A Z ha

/-- Numerical switch on six-port systems with at least three eligible squares. -/
theorem sixSwitch (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2) :
    sixBound (p-stepGap) (p+stepGap) := by
  exact @StarGap.sixSwitch p hp hp'

/-- Explicit signed bound in dimension three, including source and exit bonds. -/
theorem threeSigned (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2)
    (Λ : Finset (Fin 3 → ℤ)) (hΛ : 0 ∉ Λ)
    {I C : Type} [Fintype I] (P : I → Λ → Finset (Fin 3 → ℤ))
    (extra : I → Finset C) (a : I → ℝ)
    (hP : ∀ i, regionTrace (latticeSteps 3) Λ (P i)) (ha : ∑ i, a i = 1) :
    (p-stepGap)^2 ≤ regionProb (latticeSteps 3) Λ (p-stepGap) *
      energy a (p+stepGap) (contacts P extra) := by
  exact @StarGap.threeSigned p hp hp' Λ hΛ I C _ P extra a hP ha

/-- Explicit gap given the counting lower bound and the planar upper bound. -/
theorem threeGap (hp : 1/5 ≤ pBond (latticeSteps 3)) (hp' : pBond (latticeSteps 3) ≤ 1/2) :
    pBond (latticeSteps 3) + 1/1000000 ≤ pEIT (latticeSteps 3) := by
  exact @StarGap.threeGap hp hp'

/-- Probability of opening a prescribed subset under the independent law. -/
theorem atomCylinder {V : Type} (U e : Finset V) (t : ℝ) (he : e ⊆ U) :
    (∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S)) = t ^ #e := by
  exact @StarGap.atomCylinder V U e t he

/-- Normalization and the exact first and mixed moments in Lemma `lem:gram`. -/
theorem starGram {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ S ∈ U.powerset, 0 < 1 + shift U t h S)
    (e f : Finset V) (he : traversal U e) (hf : traversal U f) :
    (∑ S ∈ U.powerset, tilted U t h S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S * localVar U t h e S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S *
      (localVar U t h e S * localVar U t h f S)) = (t⁻¹)^#(e ∩ f) := by
  exact @StarGap.starGram V U t h hm ht ht' hs e f he hf

/-- Exact connection change for any increasing event false on the empty set.
See `eq:delta`. -/
theorem starDelta {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1)
    (P : Finset V → Prop) (hp : increasing P) (h0 : ¬ P ∅) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
      ((∑ F ∈ (U.powersetCard 3).filter P,
          (-2 * ((multiplicity U P F : ℝ) - 1) * h F + (h F)^2)) +
        t / (1-t) * ∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) := by
  exact @StarGap.starDelta V U t h hm ht P hp h0

/-- Exact signed second moment comparison for arbitrary shared pieces.
See `lem:transfer`. -/
theorem signedTransfer {Ω I C : Type} [Fintype I] (S : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Prop) (a : I → ℝ) (Y : I → Ω → ℝ)
    (parts : I → Finset C) (len : C → ℕ) (price : C → ℝ) (T : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (ha : ∑ i, a i = 1)
    (hmean : ∀ i, ∑ x ∈ S, w x * Y i x = 1)
    (hjoint : ∀ i j, ∑ x ∈ S, w x * (Y i x * Y j x) = overlapCost parts price i j)
    (hsupp : ∀ x ∈ S, ¬ A x → ∀ i, Y i x = 0)
    (ht : 0 < T) (hprice : ∀ c, 0 < price c * T ^ len c ∧ price c * T ^ len c ≤ 1) :
    1 ≤ eventMass S w A *
      energy a T (fun i j => ∑ c ∈ parts i ∩ parts j, len c) := by
  exact @StarGap.signedTransfer Ω I C _ S w A a Y parts len price T hw ha hmean hjoint hsupp ht
    hprice

/-- A uniform strict comparison for the finite square condition. -/
theorem squareGap (D : ℕ) (p : ℝ) (hD : 3 ≤ D) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧ squareBound D r t := by
  exact @StarGap.squareGap D p hD hp hp'

/-- Endpoint sampling costs at most the two factors associated with a witness. -/
theorem restoreTerminals {V B C : Type} [Fintype B] (U : B → Finset V)
    (R : Finset V) (Z : Finset C) (f : C → V) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r^2 * connectProb U (· ∈ R) (· ∈ Z.image f) r ≤ terminalProb U R Z f r := by
  exact @StarGap.restoreTerminals V B C _ U R Z f r hr hr'

/-- Signed connection estimate on arbitrary finite regions of an abelian double cover. -/
theorem cayleyGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧
      ∀ (Λ : Finset G), 0 ∉ Λ →
      ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) → ∑ i, a i = 1 →
      r^2 ≤ regionProb N Λ r * energy a t (contacts P extra) := by
  exact @StarGap.cayleyGap G _ N hN hsym p hp hp'

/-- For any rate below t and common multiplier, a finite region obstructs every law.
No consistency between the laws on different regions is required. -/
theorem cayleyTailGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hsub : ∀ r : ℝ, 0 < r → r < p → ∀ ε : ℝ, 0 < ε →
      ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε) :
    ∃ t : ℝ, p < t ∧ t < 1 ∧
      ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K := by
  exact @StarGap.cayleyTailGap G _ N hN hsym p hp hp' hsub

/-- Upper bound after summing the squares over all connecting pairs. -/
theorem starLoss {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P ≤
      t^3 * (1-t)^(#U-3) *
        (-2 * (∑ F ∈ doubleTriples U P, h F) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) * ∑ F ∈ triples U P, (h F)^2) := by
  exact @StarGap.starLoss V U t h hm ht ht' P hp

/-- The exact constant-tilt identity with the number of double triples left explicit. -/
theorem constantDelta {V : Type} (U : Finset V) (t ε : ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    let k := (↑(#U-2) : ℝ)
    eventMass U.powerset (tilted U t (fun _ => ε)) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
        (#(goodPairs U P) * k * (1 + k * (t / (1-t))) * ε^2 -
          #(doubleTriples U P) * (2*ε + ε^2)) := by
  exact @StarGap.constantDelta V U t ε hm ht P hp

/-- A larger tilt on linked triples produces a first-order saving at those triples. -/
theorem linkedDelta {V : Type} (U : Finset V) (t D ξ : ℝ) (hm : 3 ≤ #U)
    (hd : (#U : ℝ) ≤ D) (ht : 0 < t) (ht' : t < 1)
    (P : Finset V → Prop) (hp : colors U P)
    (links : Finset (Finset V)) (hl : links ⊆ doubleTriples U P) :
    eventMass U.powerset (tilted U t (linkedTilt D ξ links)) P -
      eventMass U.powerset (atom U t) P ≤ t^3 * (1-t)^(#U-3) *
        (-2 * (#(doubleTriples U P) * (ξ / D) + #links * ξ) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) *
          (2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + #links))) := by
  exact @StarGap.linkedDelta V U t D ξ hm hd ht ht' P hp links hl

/-- The repair inequality averaged over exteriors, given the weight bound
on marked preimages. M is the number of connecting pairs, J twice the number
of double triples and L the number of linked connecting triples. -/
theorem squareMass {Ω V : Type} (S : Finset Ω) (w : Ω → ℝ)
    (choices : Ω → Finset V) (repair : Ω → V → Ω)
    (M J L : Ω → ℝ) (D C : ℝ) (hd : 6 ≤ D) (hc : 0 ≤ C)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hj : ∀ x ∈ S, 0 ≤ J x) (hl : ∀ x ∈ S, 0 ≤ L x)
    (hsize : ∀ x ∈ S, (D-3) * (M x - J x) ≤ #(choices x))
    (hrepair : ∀ x ∈ S, ∀ y ∈ choices x, repair x y ∈ S)
    (himage : ∀ z ∈ S, preimageWeight S w choices repair z ≤
      w z * (C * D * J z + C * D^2 * L z)) :
    (∑ x ∈ S, w x * M x) ≤ (2*C+1) * ∑ x ∈ S, w x * (J x + D * L x) := by
  exact @StarGap.squareMass Ω V S w choices repair M J L D C hd hc hw hj hl hsize hrepair himage


/-- A tilt depending on a first round of sampling leaves the entire mixed
moment unchanged, including factors from that first round. -/
theorem conditionalProduct {Ω B V : Type} [Fintype B]
    (S : Finset Ω) (w g k : Ω → ℝ) (U : B → Finset V) (t : ℝ)
    (h : Ω → B → Finset V → ℝ)
    (hm : ∀ x, 3 ≤ #(U x)) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ z ∈ S, ∀ x, ∀ F ∈ (U x).powerset, 0 < 1 + shift (U x) t (h z x) F)
    (P Q : B → Finset V) (hP : ∀ x, traversal (U x) (P x))
    (hQ : ∀ x, traversal (U x) (Q x)) :
    let W := fun z x => tilted (U x) t (h z x)
    let Y := fun (R : B → Finset V) z (X : B → Finset V) =>
      ∏ x, localVar (U x) t (h z x) (R x) (X x)
    twoStage S w U W (fun z X => g z * Y P z X) = ∑ z ∈ S, w z * g z ∧
    twoStage S w U W (fun z X => g z * Y P z X * (k z * Y Q z X)) =
      (∑ z ∈ S, w z * (g z * k z)) * (t⁻¹)^(∑ x, #(P x ∩ Q x)) := by
  exact @StarGap.conditionalProduct Ω B V _ S w g k U t h hm ht ht' hs P Q hP hQ

/-- A finite collection of independent good blocks with conditionally independent
accepted bridges is a probability law. -/
theorem blockLaw_total {B R : Type} (n : ℕ) (U : Finset B) (V : Finset R)
    (b : B → ℝ) (r : R → ℝ) (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y)) :
    (∀ ω ∈ blockSpace n U V, 0 ≤ blockLaw n U V b r good accept ω) ∧
    ∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω = 1 := by
  exact @StarGap.blockLaw_total B R n U V b r good accept hb hr hg ha

/-- The binomial expansion of the intersection moment, indexed by all
prescribed sets of marks. See `eq:series`. -/
theorem contactExpansion {Ω M : Type} (S : Finset Ω) (w : Ω → ℝ) (A : Finset M)
    (mark : Ω → M → Prop) (z : ℝ) :
    (∑ ω ∈ S, w ω * (z+1)^#(marked mark A ω)) =
      ∑ L ∈ A.powerset, z^#L * eventMass S w (allMarked mark L) := by
  exact @StarGap.contactExpansion Ω M S w A mark z

/-- Summing the transition weights over arbitrary increasing lists. -/
theorem rowSeries {M : Type} [LinearOrder M] (A : Finset M)
    (f : M → ℝ) (K : M → M → ℝ) (F L z : ℝ)
    (h : rowBound A f K F L) (hz : 0 ≤ z) (hc : z * L < 1) :
    (∑ J ∈ A.powerset, z^#J * markCost f K J) ≤ 1 + z * F / (1 - z * L) := by
  exact @StarGap.rowSeries M _ A f K F L z h hz hc

/-- A finite-horizon estimate for the sample of blocks and bridges, uniform in
the number of units when the row bounds are uniform. -/
theorem blockMoment {B R E M : Type} [LinearOrder M] (n : ℕ)
    (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y))
    (A : Finset M) (mark : BlockSample B R n → M → Prop) (edge : M → E)
    (P : Finset E) (Q : BlockSample B R n → Finset E) (f : M → ℝ) (K : M → M → ℝ)
    (F L p : ℝ) (hp : 0 < p) (hp' : p < 1) (hc : (p⁻¹-1)*L < 1)
    (hrows : rowBound A f K F L)
    (he : ∀ ω ∈ blockSpace n U V, 0 < blockLaw n U V b r good accept ω →
      describes A mark edge P Q ω)
    (hj : contactBound (blockSpace n U V) (blockLaw n U V b r good accept) A mark f K) :
    (∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω * (p⁻¹)^#(P ∩ Q ω)) ≤
      1 + (p⁻¹-1) * F / (1 - (p⁻¹-1)*L) := by
  exact @StarGap.blockMoment B R E M _ n U V b r good accept hb hr hg ha A mark edge P Q f K F L p
    hp hp' hc hrows he hj

/-- Cubic error allowance in the row test with x = 1/(D-1). -/
theorem rowContraction (x e p L : ℝ) (hx : 0 < x) (he : 0 ≤ e)
    (hp : x+e ≤ p) (hp' : p < 1) (hl : L ≤ x+x^2+e) : (p⁻¹-1)*L < 1 := by
  exact @StarGap.rowContraction x e p L hx he hp hp' hl

theorem parityCover {E : Type} (C F : Finset E) (hF : F ⊆ C) :
    ∑ T ∈ C.powerset, parity C T * hit (F ⊆ T) = hit (F = C) := by
  exact @StarGap.parityCover E C F hF

/-- Simultaneous cycle variation for all nonempty path events and all exits.
Raw indicators keep their means and inner products under the reweighting. -/
theorem cycleVariation {E Ω : Type} (C : Finset E) (S : Finset Ω) (w : Ω → ℝ)
    (Q : Finset E → Ω → Prop) (hC : C.Nonempty)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T)) :
    let H := cycleScore C S w Q
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      let W := squareTilt S w H (Q ∅) δ
      (∀ x ∈ S, 0 ≤ W x ∧ 0 < 1+δ*H x) ∧ (∑ x ∈ S, W x = 1) ∧
      (∀ P R : Ω → Prop, cyclePath C S Q P → cyclePath C S Q R →
        (∑ x ∈ S, W x * reweight H δ P x) = eventMass S w P ∧
        (∑ x ∈ S, W x * (reweight H δ P x * reweight H δ R x)) =
          eventMass S w (fun x => P x ∧ R x)) ∧
      (∀ A : Ω → Prop, cycleExit C S Q A → eventMass S W A ≤ eventMass S w A - δ) ∧
      (∀ A : Ω → Prop, (∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → ¬ A x) →
        eventMass S W A = eventMass S w A) := by
  exact @StarGap.cycleVariation E Ω C S w Q hC hw hn hq

theorem atoms (a b d : ℕ) (r s h : ℝ) (ha : a+b ≤ d)
    (hh : 0 < h) (hr : h ≤ r) (hr' : h ≤ 1-r) (hs : 0 ≤ s) (hs' : s ≤ h^d / 2) :
    h^d / 2 ≤ weight a b r s := by
  exact StarGap.atoms a b d r s h ha hh hr hr' hs hs'

theorem cylinder (a b n : ℕ) (r s : ℝ) :
    cyl a b n r s = r^a * (1-r)^b - if n = 0 then s * (-1)^a else 0 := by
  exact StarGap.cylinder a b n r s

theorem ports (a b c : ℕ) (r s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    joinMass a b c r s = (1-(1-r)^a) * (1-(1-r)^b) - if c = 0 then s else 0 := by
  exact StarGap.ports a b c r s ha hb

theorem localBound (a b c : ℕ) (r t s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1) :
    joinMass a b c t s - joinMass a b c r 0 ≤
      ((a:ℝ)+b) * (t-r) - if c = 0 then s else 0 := by
  exact StarGap.localBound a b c r t s ha hb hr ht ht'

theorem comparison {I : Type} (A : Finset I) (w : I → ℝ) (a b c : I → ℕ)
    (r t s L D : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ D)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hw' : ∑ i ∈ A, w i ≤ 1)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ i ∈ A, 0 < b i)
    (hD : ∀ i ∈ A, (a i : ℝ)+b i ≤ D)
    (hf : A.Nonempty → ∃ i ∈ A, c i = 0 ∧ L ≤ w i)
    (hl : D * (t-r) ≤ L * s) :
    ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) t s ≤
      ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) r 0 := by
  exact StarGap.comparison A w a b c r t s L D hr ht ht' hs hd hw hw' ha hb hD hf hl

theorem cylinders {J : Type} (S : Finset J) (m n : J → ℕ) (r s : ℝ)
    (hs : 0 ≤ s) (hk : ∀ j ∈ S, m j ≤ 4)
    (hd : ∀ j ∈ S, 4 ≤ m j + n j)
    (hp : ∀ j ∈ S, 0 ≤ cyl (m j) 0 (n j) r s) :
    (∏ j ∈ S, cyl (m j) 0 (n j) r s) ≤ r^(∑ j ∈ S, m j) ∧
    ((∀ j ∈ S, m j < 4) → (∏ j ∈ S, cyl (m j) 0 (n j) r s) = r^(∑ j ∈ S, m j)) := by
  exact StarGap.cylinders S m n r s hs hk hd hp

theorem overlap (r z : ℝ) (i j k e : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ≤ r ^ k) (he : i+j ≤ k+2*e) :
    z / (r^i * r^j) ≤ (1/(r^2))^e := by
  exact StarGap.overlap r z i j k e hr hr' hz he

theorem mixture {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j) :
    (∑ x, w x * mix μ Y x) = 1 ∧
    (∑ x, w x * (mix μ Y x)^2) ≤ ∑ i, ∑ j, μ i * μ j * K i j := by
  exact StarGap.mixture w μ Y K hμ hn hy hk

theorem threshold {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (A : Finset Ω) (C : ℝ) (P : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j)
    (ha : ∀ x ∉ A, ∀ i, Y i x = 0) (hc : 0 < C)
    (hc' : ∑ i, ∑ j, μ i * μ j * K i j ≤ C)
    (hp : ∑ x ∈ A, w x = P n) (hs : ∀ l < n, P (l+1) ≤ P l) :
    1 ≤ C * P 0 := by
  exact StarGap.threshold w μ Y K A C P n hw hμ hn hy hk ha hc hc' hp hs

end StarGapChallenge
