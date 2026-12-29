module

public import LateClique.Cut
public import LateClique.HistoryLaw
public import LateClique.FinalSpan
public import LateClique.OutsideConditional
public import LateClique.OutsideDefs
public import LateClique.OutsideGeometry
public import LateClique.Records
public import LateClique.OutsideLabel
public import LateClique.OutsideLimit
public import LateClique.OutsideLaw
public import LateClique.MomentDefs
public import LateClique.Labels
public import LateClique.Packing
public import LateClique.Unpack
public import LateClique.OccurrenceMean
public import LateClique.ComponentMoments
public import LateClique.Stopped
public import LateClique.Pullback
public import LateClique.SmallCut
public import LateClique.Sides
public import LateClique.Counts
public import LateClique.Leading
public import LateClique.CutRate
public import LateClique.Medium
public import LateClique.RemainderLimit
public import LateClique.SuccessLimit
public import LateClique.RegularDisconnection
public import LateClique.Disconnection
public import LateClique.DisconnectionDefs
public import LateClique.Slot
public import LateClique.Occupancy
public import LateClique.Updates
public import LateClique.BlockMass
public import LateClique.Past
public import LateClique.PrefixMean
public import LateClique.CompareMass
public import LateClique.Shuffle
public import LateClique.Profiles
public import LateClique.Pairs
public import LateClique.Visits
public import LateClique.Encode
public import LateClique.Tally
public import LateClique.Witnesses
public import LateClique.Score
public import LateClique.ScoreBounds
public import LateClique.ScoreStep
public import LateClique.Alignment
public import LateClique.SparseWindow
public import LateClique.Mixing
public import LateClique.LowPatterns
public import LateClique.MacroCost
public import LateClique.Macro
public import LateClique.ComponentDefs
public import LateClique.Cutoff
public import LateClique.ExactStage
public import LateClique.Loss
public import LateClique.TimeScale
public import LateClique.InitialLoss
public import LateClique.SplitGraph
public import LateClique.Exterior
public import LateClique.Interleave
public import LateClique.Envelope
public import LateClique.Anchor
public import LateClique.Isolation
public import LateClique.Endpoint
public import LateClique.Continuation
public import LateClique.InterleavingError
public import LateClique.TerminalError
public import LateClique.CostComparison
public import LateClique.ComponentBounds
public import LateClique.ComponentLimit
public import LateClique.ComponentLaw
public import LateClique.Track
public import LateClique.LastMass
public import LateClique.LastBounds
public import LateClique.Survival
public import LateClique.Population
public import LateClique.Window
public import LateClique.Arrival
public import LateClique.Duration
public import LateClique.ClockLaw
public import LateClique.SmallDefs
public import LateClique.SmallState
public import LateClique.SmallLimit
public import LateClique.SmallProcess
public import LateClique.SmallLower
public import LateClique.ExposureDefs
public import LateClique.Poisson
public import LateClique.Stage
public import LateClique.Mass
public import LateClique.Root
public import LateClique.Tilt
public import LateClique.Exposure
public import LateClique.StateDefs
public import LateClique.State
public import LateClique.Transition
public import LateClique.Sectors
public import LateClique.Identification
public import LateClique.Correction
public import LateClique.Wormald
public import LateClique.TailLaw

public section
open Finset
open LateClique
open scoped Classical

namespace LateCliqueChallenge

theorem eligible (i a f : ℝ) (hi : 0 < i) (ha : 4 ≤ a) (hd : 2*i ≤ 3*a)
    (hf : a*(a-3)/2 ≤ f) : 1/f ≤ 18/i^2 := by
  exact LateClique.eligible i a f hi ha hd hf

theorem hazard (a b c a' b' c' : ℝ → ℝ)
    (hi : a 0 ≤ 1 ∧ b 0 ≤ 1 ∧ c 0 ≤ 1)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (a' t) t ∧ a' t ≤ -a t)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b (b' t) t ∧ b' t ≤ a t - b t)
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (c' t) t ∧ c' t ≤ b t - c t)
    (z : ℝ) (hz : 0 ≤ z) : c z ≤ miss z := by
  exact LateClique.hazard a b c a' b' c' hi ha hb hc z hz

theorem cutoff (m : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    m * miss (budget m) ≤ 1/8 := by
  exact LateClique.cutoff m hm hl

theorem lower (m T : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    1/(64 * Real.exp (32 + 18*T)) ≤ reserve m T * (Real.log m)^8 := by
  exact LateClique.lower m T hm hl

theorem separation (m p : ℕ → ℝ) (T : ℝ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hp : ∀ᶠ n in Filter.atTop, reserve (m n) T ≤ p n) :
    Filter.Tendsto (fun n => (m n + 4)^2 * p n) Filter.atTop Filter.atTop := by
  exact LateClique.separation m p T hm hp

theorem generator {I V : Type} (E : Finset I) (U : Finset V)
    (x y : I → V) (w : I → ℝ) (q r : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ h : V → ℝ, ∑ e ∈ E, w e * (h (x e) + h (y e)) = ∑ v ∈ U, q v * h v)
    (hr : ∀ v ∈ U, (q v - 1) * (r v ^ 2 - 1) ≤ 0) :
    ∑ e ∈ E, w e * (r (x e) * r (y e) - 1) ≤ (∑ v ∈ U, (r v ^ 2 - 1)) / 2 := by
  exact LateClique.generator E U x y w q r hw hq hr

theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by
  exact LateClique.switchBound A B p q s L R hl hr hq hf hb

theorem tailLimit (p b d g h : ℕ → ℝ) (c : ℝ)
    (hb : ∀ j, 0 < b j) (hp : p 0 = 1) (h0 : g 0 = 1)
    (hd : ∀ j, d j * p (j+1) = b j * p j + h j)
    (hg : ∀ j, g (j+1) * b j = g j * d j)
    (hc : Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 / g j) Filter.atTop (nhds c))
    (hs : Summable (fun j => g j * h j / b j))
    (hn : ∀ j, 0 < g j) :
    Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 * p j) Filter.atTop
      (nhds (c * (1 + ∑' j, g j * h j / b j))) := by
  exact LateClique.tailLimit p b d g h c hb hp h0 hd hg hc hs hn

theorem terminal (V : Type) [Fintype V] (d : ℕ) (f : Graph V → ℝ) (t : ℕ) :
    run d f (d * Fintype.card V / 2 + t) emptyGraph =
      run d f (d * Fintype.card V / 2) emptyGraph := by
  exact LateClique.terminal V d f t

theorem completion (V : Type) [Fintype V] (d : ℕ) (U : Finset V) (G : Graph V)
    (hd : 1 ≤ d) (hg : Valid d U G) (he : Even (deficit d U G))
    (ht : 4 * (d+1)^3 ≤ deficit d U G) :
    ∃ J : Graph V, prepared d U J ∧ ∀ x y, G x y → J x y := by
  exact LateClique.completion V d U G hd hg he ht

theorem reservation (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset (Fin n), #Uᶜ = k →
      Even (d * #U) →
      c ≤ run d (indicator (prepared d U)) (d * #U / 2) emptyGraph *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by
  exact LateClique.reservation d k hd

theorem fixedFinish (d k : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) → ∀ S : Finset (Fin n), #S = k →
      Even (d*k) → ∀ F : Graph (Fin n), prepared d S F →
      c ≤ process d (fun G => regular d G ∧ ∀ x y, F x y → G x y) *
        ((n:ℝ) * (Real.log n)^(d-1))^k := by
  exact LateClique.fixedFinish d k hd

theorem cliqueLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      c ≤ process (V := Fin n) d (fun G => regular d G ∧ disconnected G ∧
        ∃ S : Finset (Fin n), #S = d+1 ∧ separated G S ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y) * (Real.log n)^(d^2-1) := by
  exact LateClique.cliqueLower d hd

theorem logarithmicLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      0 < finish n d ∧ c ≤ joint n d * (Real.log n)^(d^2-1) ∧
        c ≤ conditional n d * (Real.log n)^(d^2-1) := by
  exact LateClique.logarithmicLower d hd

theorem wormald :
    Filter.Tendsto (fun m : ℕ => ((2*m : ℕ) : ℝ)^2 * conditional (2*m) 3)
      Filter.atTop Filter.atTop := by
  exact LateClique.wormald

theorem tailLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      (∀ J : ℕ, 1 ≤ J → scaled E J < 2^k * L ∧
        2^k * L ≤ scaled E J + tailError d J E J) ∧
      Filter.Tendsto (fun J => tailError d J E J) Filter.atTop (nhds 0) := by
  exact LateClique.tailLaw hk hd E he

theorem cliqueLimit (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, ((d+1).factorial:ℝ) < 2^(d+1) * L ∧
      Filter.Tendsto (fun j : ℕ =>
        (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) := by
  exact LateClique.cliqueLimit d hd

theorem tailLower {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E)
    {L : ℝ} (hL : Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j)
      Filter.atTop (nhds L)) (J : ℕ) :
    scaled E J + rising 0 J k * (∑ p ∈ E, tailProb E (E.erase p) J) /
      (2*(J:ℝ)+k+1) < 2^k * L := by
  exact LateClique.tailLower hk hd E he hL J

theorem tailProcess {m k d j : ℕ}
    (E U : EdgeSet k) (he : Target d E) (hu : U ⊆ E)
    (R : Finset (Fin m)) (hr : #R = 2*j) (G : Graph (Fin k ⊕ Fin m))
    (hg : LastState d E U R G) :
    run d (indicator (realizes d E)) (#U+j) G = tailProb E U j := by
  exact LateClique.tailProcess E U he hu R hr G hg

theorem exposureMean {V : Type} [Fintype V] (d b M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2) (T : ℝ) (hT : 0 ≤ T) :
    observe d (mass d b) t (emptyGraph : Graph V) T ≤
      Real.exp (600*(d:ℝ)^4/M) * (Fintype.card V * poisson (d-b) T) := by
  exact LateClique.exposureMean d b M t hd hm ht T hT

theorem exposureTail {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T z c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    observe d (fun G x => if mass d 0 G x ≤ z then 1 else 0) t
        (emptyGraph : Graph V) T ≤
      Real.exp (c*z/(2*(1-c)) - c * (Fintype.card V * poisson d T)/2) := by
  exact LateClique.exposureTail d M t hd hm ht T z c hT hc hc'

theorem smallLimit (k : ℕ) :
    Filter.Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * smallProb k j)
      Filter.atTop (nhds (∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by
  exact LateClique.smallLimit k

theorem smallProcess {V : Type} [Fintype V] {d k j t : ℕ}
    (S : Finset V) (hs : #S = k) (hk : 1 ≤ k) (hd : k ≤ d)
    (G : Graph V) (hg : SmallState d S G) (ha : #(active d Sᶜ G) = 2*j)
    (ht : deficit d univ G / 2 ≤ t) :
    run d (indicator (smallFinish d S)) t G = smallProb k j ∧
      smallProb k j = ∏ i ∈ range k, ((2*i+1:ℕ):ℝ) / ((2*j+2*i+1:ℕ):ℝ) := by
  exact LateClique.smallProcess S hs hk hd G hg ha ht

theorem smallLower (d k : ℕ) (hk : 1 ≤ k) (hd : k ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*(n-k)) →
      c ≤ process (V := Fin n) d (fun G => disconnected G ∧
        ∃ S : Finset (Fin n), #S = k ∧ smallFinish d S G) *
          (Real.log n)^(k*(d-1)) := by
  exact LateClique.smallLower d k hk hd

theorem rapidExposure {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    track d (fun _ x => if 0 ≤ x then 1 else 0) t (emptyGraph : Graph V) T ≤
      Real.exp (c*(2*M+1)/(2*(1-c)) - c*(Fintype.card V * poisson d T)/2) := by
  exact LateClique.rapidExposure (V := V) d M t hd hm ht T c hT hc hc'

theorem clockLaw (d : ℕ) (hd : 2 ≤ d) (M : ℕ → ℕ)
    (hm : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun m : ℕ => (M m:ℝ)^3 / Real.log m)
      Filter.atTop (nhds 0)) (ε : ℝ) (he : 0 < ε) :
    Filter.Tendsto (fun m => clockSuccess d m (M m) ε)
      Filter.atTop (nhds 1) := by
  exact LateClique.clockLaw d hd M hm hs ε he

theorem finishLaw (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n => finish n d) (evenOrders d) (nhds 1) := by
  exact LateClique.finishLaw d hd

theorem cutBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 1 ≤ k → C*k ≤ m →
      process d (fun G => separated G (leftSide k m)) ≤
        (C*k / (m * (Real.log ((m:ℝ)/k))^(d-1)))^k := by
  exact LateClique.cutBound d hd

theorem prescribedLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k)
    (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
        process (V := Fin k ⊕ Fin m) d (realizes d E))
        (evenOrders d) (nhds ((2*((d-1).factorial:ℝ))^k * L)) := by
  exact LateClique.prescribedLaw hk hd E he

theorem tinyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (hkd : k ≤ d) :
    Filter.Tendsto (fun m : ℕ => costScale d (m+k)^k *
      process d (smallFinish d (leftSide k m))) (evenOrders d)
      (nhds (((d-1).factorial:ℝ)^k * ∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by
  exact LateClique.tinyLaw hk hd hkd

theorem macroscopic (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      process (V := Fin n) d (emptyCut η) ≤ Real.exp (-c*n) := by
  exact LateClique.macroscopic d hd η hη

theorem disconnectionLaw (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, Filter.Tendsto (fun j : ℕ =>
      (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) ∧
      ((d-1).factorial:ℝ)^(d+1) < regularConstant d L ∧
      Filter.Tendsto (fun n => conditional n d * (Real.log n)^(d^2-1))
        (evenOrders d) (nhds (regularConstant d L)) ∧
      Filter.Tendsto (fun n => rareRegularShape n d) (evenOrders d) (nhds 1) ∧
      Filter.Tendsto (fun n => raw n d * (Real.log n)^(minimumSize n d * (d-1)) /
        smallConstant d (minimumSize n d)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => rareShape n d) Filter.atTop (nhds 1) := by
  exact LateClique.disconnectionLaw d hd

theorem componentMoments {s K d : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ K)
    (m r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (F : EdgeSet K)
    (hf : Target d F) (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (e : Pieces m r ≃ Fin K) (he : assembles e E F) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^K * tailProb F F j)
        Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n => mixedMoment n d r E * (Real.log n)^(K*(d-1)))
        (evenOrders d)
        (nhds ((2*((d-1).factorial:ℝ))^K * L / automorphismFactor r E)) := by
  exact LateClique.componentMoments hd hk m r E F hf hc hi e he

theorem outsideLaw (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (∀ n : ℕ, 4*k ≤ n → ∑ F ∈ shapes d k, outsideShape n d F = outsideMass n d k) ∧
    ∃ A : EdgeSet k → ℝ,
      (∀ F ∈ shapes d k, ∃ L : ℝ, 0 < L ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds L) ∧
        A F = (2*((d-1).factorial:ℝ))^k * L / k.factorial ∧
        Filter.Tendsto (fun n => outsideShape n d F * (Real.log n)^(k*(d-1)))
          (evenOrders d) (nhds (A F))) ∧
      Filter.Tendsto (fun n => outsideMass n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) ∧
      Filter.Tendsto (fun n => outsideTail n d k * (Real.log n)^(k*(d-1)))
        (evenOrders d) (nhds (∑ F ∈ shapes d k, A F)) := by
  exact LateClique.outsideLaw d k hd hk

theorem conditionedOutside (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hs : (shapes d k).Nonempty) :
    (evenOrders d).NeBot ∧
      (∀ᶠ n in evenOrders d, 0 < finish n d ∧ 0 < outsideTail n d k) ∧
      Filter.Tendsto (fun n => outsideMass n d k / outsideTail n d k)
        (evenOrders d) (nhds 1) ∧
      ∃ L : EdgeSet k → ℝ, ∀ F ∈ shapes d k, 0 < L F ∧
        Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb F F j)
          Filter.atTop (nhds (L F)) ∧
        Filter.Tendsto (fun n => outsideShape n d F / outsideTail n d k)
          (evenOrders d) (nhds (L F / ∑ H ∈ shapes d k, L H)) := by
  exact LateClique.conditionedOutside d k hd hk hs

open Filter Topology in
theorem cubicConstant :
    ∃ L : ℝ, Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb (fullSet 4) (fullSet 4) j)
      atTop (𝓝 L) ∧
      74310320052973 / 10^12 < regularConstant 3 L ∧ regularConstant 3 L < 74310320052978 / 10^12 ∧
      Tendsto (fun n => conditional n 3 * (Real.log n)^8) (evenOrders 3)
        (𝓝 (regularConstant 3 L)) := by
  exact LateClique.cubicConstant

theorem scheduleLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    0 < normalizer E ∧
    Filter.Tendsto (scaled E) Filter.atTop (nhds (normalizer E)) ∧
    HasSum (scheduleProb E) 1 ∧
    (∀ σ, 0 ≤ scheduleProb E σ) ∧
    (∀ σ, 0 < scheduleProb E σ ↔ admissible E (firstRank σ) σ) ∧
    ∀ j : ℕ, HasSum (fun σ => if firstRank σ ≤ j then scheduleProb E σ else 0)
      (scaled E j / normalizer E) := by
  exact LateClique.scheduleLaw hk hd E he

theorem rankTail {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ S : ℝ, 0 < S ∧
      Filter.Tendsto (fun j : ℕ => rising 0 j k * ∑ p ∈ E, tailProb E (E.erase p) j)
        Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ) * (1 - scaled E j / normalizer E))
        Filter.atTop (nhds (S / (2 * normalizer E))) ∧
      Filter.Tendsto (fun r : ℕ => ∑ j ∈ range r, (1 - scaled E j / normalizer E))
        Filter.atTop Filter.atTop := by
  exact LateClique.rankTail hk hd E he

theorem historyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    (∀ᶠ m in evenOrders d, 0 < process (V := Fin k ⊕ Fin m) d (realizes d E)) ∧
    ∀ g : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ,
      (∀ m σ w, 0 ≤ g m σ w ∧ g m σ w ≤ 1) →
      Filter.Tendsto (fun m : ℕ => markedMean d E (g m) /
        process (V := Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (g m))
        (evenOrders d) (nhds 0) := by
  exact LateClique.historyLaw hk hd E he

theorem meanRank {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    Filter.Tendsto (fun m : ℕ =>
      markedMean (m:=m) d E (fun σ _ => firstRank σ) /
        process (V := Fin k ⊕ Fin m) d (realizes d E))
      (evenOrders d) Filter.atTop := by
  exact LateClique.meanRank hk hd E he

theorem disconnectedHistoryLaw (d : ℕ) (hd : 3 ≤ d) :
    (∀ᶠ m in evenOrders d, 0 < joint (m+(d+1)) d) ∧
    ∀ f : ∀ m, EdgeHistory (Fin (m+(d+1))) → ℝ,
      (∀ m w, 0 ≤ f m w ∧ f m w ≤ 1) →
      Filter.Tendsto (fun m : ℕ =>
        disconnectedHistory (m+(d+1)) d (f m) -
          independentMean d (fullSet (d+1)) (uniformSites (d+1) m (f m)))
        (evenOrders d) (nhds 0) := by
  exact LateClique.disconnectedHistoryLaw d hd

theorem cliqueTiming (d : ℕ) (hd : 3 ≤ d) (j : ℕ) :
    Filter.Tendsto (fun m => timing d m j) (evenOrders d)
      (nhds (rankCDF (fullSet (d+1)) j)) := by
  exact LateClique.cliqueTiming d hd j

theorem cubicMedian :
    ∃ C : ℝ, Filter.Tendsto (fun n => conditional n 3 * (Real.log n)^8)
        (evenOrders 3) (nhds C) ∧
      rankCDF (fullSet 4) 0 = 16 / C ∧
      21531 / 10^5 < rankCDF (fullSet 4) 0 ∧ rankCDF (fullSet 4) 0 < 21532 / 10^5 ∧
      46362 / 10^5 < rankCDF (fullSet 4) 2 ∧ rankCDF (fullSet 4) 2 < 46363 / 10^5 ∧
      53754 / 10^5 < rankCDF (fullSet 4) 3 ∧ rankCDF (fullSet 4) 3 < 53755 / 10^5 := by
  exact LateClique.cubicMedian

theorem finalSpanLaw :
    (∀ d : ℕ, 3 ≤ d → Filter.Tendsto (spanMean d) (evenOrders d) Filter.atTop) ∧
    (∀ᶠ m in evenOrders 3, 1/2 < spanTail 3 m 8 ∧ spanTail 3 m 9 < 1/2) := by
  exact LateClique.finalSpanLaw

end LateCliqueChallenge
