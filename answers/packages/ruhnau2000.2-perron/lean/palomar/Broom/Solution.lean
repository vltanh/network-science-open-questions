module

public import Broom.DeepLayer
public import Broom.FirstLayer
public import Broom.Fork
public import Broom.ForkAttainment
public import Broom.ForkEstimates
public import Broom.ForkGap
public import Broom.ForkOrder
public import Broom.ForkTopology
public import Broom.Prefix
public import Broom.RadiusStability
public import Broom.RunnerUp
public import Broom.Stability
public import Broom.WeightStability

public import Broom.Normalization

public section
open Finset
open Broom
open scoped Classical

namespace BroomChallenge

theorem tree (x : ℝ) (r h : ℕ → ℝ) (H : Profile x r h)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    r (k+m) * p ≤ a ∧ h (k+m) * p ≤ a+s := by
  exact Broom.tree x r h H p a s k m F

theorem merge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : Antitone (fun i => f (i+1) - f i)) : SubAdd f := by
  exact Broom.merge f hz hd

theorem costs (x : ℝ) (r h c : ℕ → ℝ) (H : Profile x r h)
    (hr : Antitone (fun i => gain r (i+1) - gain r i))
    (hc : SubAdd c) (hz : c 0 = 0) (he : ∀ i, c i ≤ tail r h i)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    (k * r 1 + gain r m) * p ≤ a ∧ c m * p ≤ s := by
  exact Broom.costs x r h c H hr hc hz he p a s k m F

theorem slope (q z l v : ℝ) (hq : 0 < q) (hu : q ≤ 51/100)
    (hz : 0 < z) (hb : z ≤ q^2) (hl : 3 ≤ l)
    (hroot : 2*q-1 ≤ z^2*q^2)
    (hv : l*z*q^2 - (2*q-1)/(1-q)^2 ≤ (1-q^2)*v) : 0 < v := by
  exact Broom.slope q z l v hq hu hz hb hl hroot hv

theorem limitCost (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    1 + (q + 1/q) + q^2/(1-q) = 4 + (2*q-1)^2/(q*(1-q)) := by
  exact Broom.limitCost q hq hu

theorem pathClosed (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    pathRatio (q + 1/q) j = q*(1-q^(2*j))/(1-q^(2*j+2)) ∧
    pathMass (q + 1/q) j = q*(1-q^j)/((1-q)*(1+q^(j+1))) := by
  exact Broom.pathClosed q hq hu j

theorem pathBoundary (j : ℕ) :
    pathRatio 2 j = (j : ℝ)/(j+1) ∧ pathMass 2 j = (j : ℝ)/2 := by
  exact Broom.pathBoundary j

theorem pathIncrements (x : ℝ) (hx : 2 ≤ x) :
    StrictMono (pathRatio x) ∧ StrictMono (pathMass x) ∧
    StrictAnti (fun i => pathRatio x (i+1) - pathRatio x i) ∧
    Antitone (fun i => pathMass x (i+1) - pathMass x i) := by
  exact Broom.pathIncrements x hx

theorem strictMerge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : StrictAnti (fun i => f (i+1) - f i))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i+j) < f i + f j := by
  exact Broom.strictMerge f hz hd i j hi hj

theorem pathProfile (x : ℝ) (hx : 2 ≤ x) :
    Profile x (pathRatio x) (pathMass x) ∧
    StrictAnti (fun i => gain (pathRatio x) (i+1) - gain (pathRatio x) i) := by
  exact Broom.pathProfile x hx

theorem pathDeterminant (x : ℝ) (k j : ℕ) (hkj : k ≤ j) :
    pathPolynomial x (k+1) * pathPolynomial x (j+1) -
      pathPolynomial x k * pathPolynomial x (j+2) = pathPolynomial x (j-k) := by
  exact Broom.pathDeterminant x k j hkj

theorem deepIncrement (x : ℝ) (hx : 2 ≤ x) (j : ℕ) :
    pathDeep x (j+2) - pathDeep x (j+1) =
      (∑ k ∈ range (j+1), pathPolynomial x (k+1)) /
        (pathPolynomial x (j+1) * pathPolynomial x (j+2)) := by
  exact Broom.deepIncrement x hx j

theorem tailSubadditive (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    Antitone (fun i => pathDeep x (i+2) - pathDeep x (i+1)) ∧
    SubAdd (fun i => pathDeep x (i+1)) := by
  exact Broom.tailSubadditive x hx

theorem pathTree (x : ℝ) (hx : 2 ≤ x) (p a s : ℝ) (k m : ℕ)
    (F : Forest x p k m a s) :
    pathRatio x (k+m) * p ≤ a ∧ pathMass x (k+m) * p ≤ a+s := by
  exact Broom.pathTree x hx p a s k m F

theorem rootCosts (x : ℝ) (hx : 2 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) :
    (k : ℝ)/x + pathRatio x (m+1) ≤ a ∧ pathRatio x 2 * pathMass x m ≤ s := by
  exact Broom.rootCosts x hx a s k m F

theorem strongRootCosts (x : ℝ) (hx : Real.sqrt 5 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) : pathDeep x (m+1) ≤ s := by
  exact Broom.strongRootCosts x hx a s k m F

theorem pathAntitone (j : ℕ) :
    AntitoneOn (fun x => pathRatio x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathMass x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathDeep x j) (Set.Ici 2) := by
  exact Broom.pathAntitone j

theorem pathLimit (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    Filter.Tendsto (pathRatio (q+1/q)) Filter.atTop (nhds q) ∧
    Filter.Tendsto (pathDeep (q+1/q)) Filter.atTop (nhds (q^2/(1-q))) := by
  exact Broom.pathLimit q hq hu

theorem degreeSixRoot (j : ℕ) (hj : 2 ≤ j) :
    ∃ μ : ℝ, 62/25 < μ ∧ μ < 5/2 ∧ μ = 5/μ + pathRatio μ j ∧
      ∀ x : ℝ, 2 ≤ x → x = 5/x + pathRatio x j → x = μ := by
  exact Broom.degreeSixRoot j hj

theorem pathDerivative (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) (hj : 1 ≤ j) :
    (j+1 : ℝ)*q^(j+2) - (2*q-1)/(1-q)^2 ≤
      (1-q^2) * deriv (pathCost j) (q+1/q) := by
  exact Broom.pathDerivative q hq hu j hj

theorem feasibleIncreasing (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    StrictMonoOn (pathCost j) (Set.Ici μ) := by
  exact Broom.feasibleIncreasing j hj μ hm he

theorem degreeSixBound (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) (x s : ℝ) (hx : 2 ≤ x)
    (F : Forest x 1 6 (j-1) x s) :
    pathCost j μ ≤ 1+x+s ∧ (pathCost j μ = 1+x+s → x = μ) := by
  exact Broom.degreeSixBound j hj μ hm he x s hx F

theorem degreeSixUpper (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    pathCost j μ < pathCost j (5/2) ∧ pathCost j (5/2) < 4 := by
  exact Broom.degreeSixUpper j hj μ hm he

theorem degreeSixLimit (μ : ℕ → ℝ)
    (hμ : ∀ j : ℕ, 2 ≤ j → 2 ≤ μ j ∧ μ j = 5/μ j + pathRatio (μ j) j) :
    Filter.Tendsto μ Filter.atTop (nhds (5/2)) ∧
    Filter.Tendsto (fun j => 1 / pathCost j (μ j)) Filter.atTop (nhds (1/4)) := by
  exact Broom.degreeSixLimit μ hμ

theorem upperAtNine (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ 3) :
    pathCost 3 μ < 1 + Real.sqrt 8 := by
  exact Broom.upperAtNine μ hm he

theorem smallRadius (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hx : x ≤ Real.sqrt 5) :
    (n ≤ 9 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧ (10 ≤ n → 4 < S) := by
  exact Broom.smallRadius n d x S R h hx

theorem degreeSevenEight (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d = 7 ∨ d = 8) : pathCost (n-6) (5/2) < S := by
  exact Broom.degreeSevenEight n d x S R h hd

theorem uniformComparison (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    pathCost m (5/2) < pathCost (m+1) x := by
  exact Broom.uniformComparison m hm x hx

theorem lowDegree (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d ≤ 5) (hx : Real.sqrt 5 ≤ x) :
    (n ≤ 8 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧
    (9 ≤ n → pathCost (n-6) (5/2) < S) := by
  exact Broom.lowDegree n d x S R h hd hx

theorem starOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : n ≤ 8) :
    1 + Real.sqrt ((n:ℝ)-1) ≤ S ∧
    (1 + Real.sqrt ((n:ℝ)-1) = S → d+1 = n ∧ x = Real.sqrt ((n:ℝ)-1)) := by
  exact Broom.starOptimum n d x S R hn

theorem broomOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : 9 ≤ n)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ ≤ S ∧ (pathCost (n-6) μ = S → d = 6 ∧ x = μ) := by
  exact Broom.broomOptimum n d x S R hn μ hm he

theorem peakForest {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (y : ℝ) (hy : x ≤ y) :
    Forest y 1 (G.degree o) (Fintype.card V - G.degree o - 1)
      x ((∑ v, w v) - 1 - x) := by
  exact Broom.peakForest G C o x w E y hy

theorem peakRadius {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    1 < x ∧ x ≤ G.degree o ∧ 2 ≤ G.degree o ∧ (G.degree o : ℝ) ≤ x^2 ∧
    ((G.degree o : ℝ) = x^2 ↔ G = SimpleGraph.starGraph o) := by
  exact Broom.peakRadius G C o x w E hn

theorem graphRootData {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    RootData (Fintype.card V) (G.degree o) x (∑ v, w v) := by
  exact Broom.graphRootData G C o x w E hn

theorem tinyOrders {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : Fintype.card V ≤ 2) :
    G = SimpleGraph.starGraph o ∧ (∀ v, w v = 1) ∧ x + 1 = Fintype.card V := by
  exact Broom.tinyOrders G C o x w E hn

theorem graphStar {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    1 + Real.sqrt ((Fintype.card V:ℝ)-1) ≤ ∑ v, w v ∧
    (1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v ↔ G = SimpleGraph.starGraph o) := by
  exact Broom.graphStar G C o x w E hn hu

theorem graphBroom {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    pathCost (Fintype.card V - 6) μ ≤ ∑ v, w v ∧
    (pathCost (Fintype.card V - 6) μ = ∑ v, w v ↔ RootBroom G o (Fintype.card V - 6)) := by
  exact Broom.graphBroom G C o x w E hn μ hm he

theorem starAttainment {V : Type} [Fintype V] [DecidableEq V] (o : V)
    (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (SimpleGraph.starGraph o).Connected ∧
    ∃ w : V → ℝ, Peak (SimpleGraph.starGraph o) o (Real.sqrt ((Fintype.card V:ℝ)-1)) w ∧
      1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v := by
  exact Broom.starAttainment o hn hu

theorem broomAttainment (m : ℕ) (h : 3 ≤ m) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ m) :
    Fintype.card (Fin 5 ⊕ Fin (m+1)) = m+6 ∧ (broomGraph m).Connected ∧
    RootBroom (broomGraph m) (.inr 0) m ∧
    ∃ w : Fin 5 ⊕ Fin (m+1) → ℝ, Peak (broomGraph m) (.inr 0) μ w ∧
      pathCost m μ = ∑ v, w v := by
  exact Broom.broomAttainment m h μ hm he

theorem perronExists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) :
    ∃ (x : ℝ) (w : V → ℝ), UnitMass G x w := by
  exact Broom.perronExists G C

theorem perronDominates {V K : Type} [Fintype V] [NormedField K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (w : V → ℝ) (E : UnitMass G x w)
    (y : K) (z : V → K) (ne : ∃ v, z v ≠ 0)
    (eqn : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    ‖y‖ ≤ x := by
  exact Broom.perronDominates G x w E y z ne eqn

theorem perronUnique {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Connected) (x y : ℝ) (w z : V → ℝ) (hw : ∀ v, 0 < w v) (hz : ∀ v, 0 < z v)
    (ew : ∀ v, (∑ u ∈ G.neighborFinset v, w u) = x * w v)
    (ez : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    x = y ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, w v = c * z v := by
  exact Broom.perronUnique G C x y w z hw hz ew ez

theorem normalizePeak {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w) :
    UnitMass G x (fun v => w v / ∑ u, w u) ∧
    (∀ v, w v / (∑ u, w u) ≤ 1 / (∑ u, w u)) ∧
    (∑ v, (1-w v)) = (Fintype.card V:ℝ) - ∑ v, w v := by
  exact Broom.normalizePeak G o x w E

theorem starShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) (o : V) :
    w o ≤ 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    (w o = 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔ G = SimpleGraph.starGraph o) := by
  exact Broom.starShare G C x w E hn hu o

theorem broomShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 9 ≤ Fintype.card V) (o : V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    w o ≤ 1/pathCost (Fintype.card V-6) μ ∧
    (w o = 1/pathCost (Fintype.card V-6) μ ↔ RootBroom G o (Fintype.card V-6)) := by
  exact Broom.broomShare G C x w E hn o μ hm he

theorem starDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔
      G = SimpleGraph.starGraph o) := by
  exact Broom.starDeficit G C o x w E hn hu

theorem broomDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ↔
      RootBroom G o (Fintype.card V-6)) := by
  exact Broom.broomDeficit G C o x w E hn μ hm he

theorem radiusStability (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n d : ℕ) (x S : ℝ), RootData n d x S →
      N ≤ n → S ≤ 4 + δ → |x - 5/2| < ε := by
  exact Broom.radiusStability ε hε

theorem firstForkGap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hx : |x - 5/2| < 1/1000) : 4 + w (p i)/16 < ∑ v, w v := by
  exact Broom.firstForkGap G o x w E L p i F hx

theorem forkStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ (RootBroom G o (Fintype.card V - 6) ∨
        ∃ L p i, k ≤ i ∧ FirstFork G o L p i) := by
  exact Broom.forkStability k ε hε

theorem peakStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R N : ℕ) (δ : ℝ), k ≤ R ∧ 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ ∃ L p, BroomPrefix G o L p (R+1) ∧
        (∑ v ∈ L, |w v - 2/5|) + (∑ j ∈ range (R+1), |w (p j) - (1/2:ℝ)^j|) +
        (∑ v ∈ univ \ (L ∪ (range (R+1)).image p), w v) + (1/2:ℝ)^R < ε := by
  exact Broom.peakStability k ε hε

theorem eventualBroom :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (∑ v, w v ≤ 4 ↔ RootBroom G o (Fintype.card V - 6)) := by
  exact Broom.eventualBroom

theorem otherForkBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hi : 12 ≤ i) (hx : |x - 5/2| < 1/1000)
    (h : ¬ RootFork G o (Fintype.card V - 8)) :
    4 + 128 / 2 ^ Fintype.card V < ∑ v, w v := by
  exact Broom.otherForkBound G o x w E L p i F hi hx h

theorem forkCost {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (i : ℕ) (F : RootFork G o i) :
    5/2 < x ∧ (∑ v, w v) < 4 + 128 / 2 ^ Fintype.card V := by
  exact Broom.forkCost G o x w E i F

theorem forkAttainment (i : ℕ) (hi : 2 ≤ i) :
    Fintype.card (Fin 7 ⊕ Fin (i+1)) = i+8 ∧ (forkGraph i).Connected ∧
    RootFork (forkGraph i) (.inr 0) i ∧
    ∃ (x : ℝ) (w : Fin 7 ⊕ Fin (i+1) → ℝ), Peak (forkGraph i) (.inr 0) x w := by
  exact Broom.forkAttainment i hi

theorem forkLimit :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ)
      (_E : Peak G o x w) (i : ℕ) (_F : RootFork G o i) (_hn : N ≤ Fintype.card V),
      |2 ^ Fintype.card V * ((∑ v, w v) - 4) - 128| < ε := by
  exact Broom.forkLimit

theorem forkInterval {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (hn : 64 ≤ Fintype.card V) :
    ((∑ j, w j) ≤ 4 ↔ RootBroom G o (Fintype.card V-6)) ∧
    (4 < ∑ j, w j ∧ (∑ j, w j) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
      RootFork G o (Fintype.card V-8)) := by
  exact Broom.forkInterval G C o x w E hn

theorem secondExtremum :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (4 < ∑ v, w v ∧ (∑ v, w v) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
        RootFork G o (Fintype.card V - 8)) := by
  exact Broom.secondExtremum

theorem runnerUp :
    ∃ N : ℕ, ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (y : ℝ) (v : W → ℝ)
      (_P : Peak H a y v) (_n : Fintype.card W = Fintype.card V)
      (_hn : N ≤ Fintype.card V) (_F : RootFork H a (Fintype.card W - 8)),
      ((∑ j, v j) ≤ (∑ j, w j) ↔ ¬ RootBroom G o (Fintype.card V - 6)) ∧
      ((∑ j, v j) = (∑ j, w j) ↔ RootFork G o (Fintype.card V - 8)) := by
  exact Broom.runnerUp

end BroomChallenge
