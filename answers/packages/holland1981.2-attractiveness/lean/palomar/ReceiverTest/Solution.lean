module

public import ReceiverTest.Balance
public import ReceiverTest.Wilks
public import ReceiverTest.PluginCriterion
public import ReceiverTest.IsolateMatchingLimit
public import ReceiverTest.FixedMutual
public import ReceiverTest.CellCoupling
public import ReceiverTest.SparseEstimate
public import ReceiverTest.GraphThreshold

public import ReceiverTest.DyadGain
public import ReceiverTest.DyadMean
public import ReceiverTest.DevianceBound
public import ReceiverTest.PoissonVariance
public import ReceiverTest.Reference
public import ReceiverTest.PoissonNormal
public import ReceiverTest.ThresholdNormal
public import ReceiverTest.ThresholdSmall
public import ReceiverTest.Threshold
public import ReceiverTest.Critical

public import ReceiverTest.Fit
public import ReceiverTest.Network
public import ReceiverTest.Normal
public import ReceiverTest.Expansion
public import ReceiverTest.Transport

public section
open Finset
open ReceiverTest
open scoped Classical

namespace ReceiverTestChallenge

theorem full {V : Type} [Fintype V] (a b : V → ℝ) (hb : ∑ j, b j = 0) :
    energy a b = Fintype.card V * (totalSq a + totalSq b) := by
  exact ReceiverTest.full a b hb

theorem loops {V : Type} [Fintype V] (a b : V → ℝ) :
    totalSq (fun i => a i + b i) ≤ 2 * (totalSq a + totalSq b) := by
  exact ReceiverTest.loops a b

theorem interaction (p q r s m a b c : ℝ) (hm : 0 ≤ m)
    (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s) :
    m / 4 ≤ loss p q r s a b c := by
  exact ReceiverTest.interaction p q r s m a b c hm hp hq hr hs

theorem profile (u t a : ℝ) (ha : 0 < a) :
    2*u*t - a*t^2 ≤ u^2/a := by
  exact ReceiverTest.profile u t a ha

theorem equalityGain {V : Type} [Fintype V] (d m : ℝ) (v : V → ℝ)
    (hd : 0 < d) (hm : 0 < m) (hv : ∑ j, v j = Fintype.card V*m)
    (hn : 0 < Fintype.card V) :
    (∑ j, D d (v j)) - D (Fintype.card V*d) (∑ j, v j) = ∑ j, D m (v j) := by
  exact ReceiverTest.equalityGain d m v hd hm hv hn

theorem quadratic {V : Type} [Fintype V] (z : V → ℝ) (d : ℝ)
    (hn : 0 < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    (∑ i, (z i - t/n)^2 / d) = (∑ i, (z i)^2 / d) - t^2/(n*d) := by
  exact ReceiverTest.quadratic z d hn

theorem residual {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    spread d z - ((∑ j, (z j)^2 / d) - t^2/(n*d)) =
      (∑ j, rem d (z j)) - rem (n*d) t := by
  exact ReceiverTest.residual d z

theorem envelope (b u v w M R : ℝ) (h₁ : |2*b-u| ≤ R)
    (h₂ : |u-v| ≤ M) (h₃ : w = -2*b + v) :
    |w| ≤ M + R := by
  exact ReceiverTest.envelope b u v w M R h₁ h₂ h₃

theorem jump (p q a b x L E : ℝ) (hp : 0 ≤ p) (hq : |p-q| ≤ x)
    (ha : |a-b| ≤ E) (hb : |b| ≤ L) :
    |p*a-q*b| ≤ p*E+x*L := by
  exact ReceiverTest.jump p q a b x L E hp hq ha hb

theorem marginProxy {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    let x := fun i j => u i * v j / m
    (∑ i, ∑ j, if i = j then 0 else x i j * x j i) =
      ((∑ i, u i * v i)/m)^2 - ∑ i, (u i*v i/m)^2 := by
  exact ReceiverTest.marginProxy u v m

theorem fixedMargins {V : Type} [Fintype V] (u v : V → ℝ) (x : V → V → ℝ)
    (k : ℝ) (hm : ∑ i, u i = ∑ j, v j) (hp : 0 < ∑ i, u i)
    (hr : ∀ i, ∑ j, x i j = u i) (hc : ∀ j, ∑ i, x i j = k * v j) :
    k = 1 := by
  exact ReceiverTest.fixedMargins u v x k hm hp hr hc

theorem projected (s c d a : ℝ) (hd : 0 < d) :
    s - c^2/d ≤ s - 2*a*c + a^2*d ∧
    s - 2*(c/d)*c + (c/d)^2*d = s - c^2/d := by
  exact ReceiverTest.projected s c d a hd

theorem kernel (t : ℝ) (ht : 0 < t)
    (h : t < 1 → 2*t/(2-t) < -Real.log (1-t)) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by
  exact ReceiverTest.kernel t ht h

theorem endpoints (u v : ℝ)
    (hu : u ≤ 2*(9/20)*(799/1000 + 9/20*(6932/10000)))
    (hv : 693/1000 + 606/1000*((1/2+1/24)*(693/1000)+109/800) ≤ v) :
    u < 1 ∧ 1 < v := by
  exact ReceiverTest.endpoints u v hu hv

theorem tangent (d y : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hy : 2 ≤ y) (hl : Real.log (2/d) ≤ 3/2) :
    D d y - 1 ≤ y*(y-1) := by
  exact ReceiverTest.tangent d y hd hd' hy hl

theorem deviation (y : ℝ) :
    (y*(y-1))^2 =
      y*(y-1)*(y-2)*(y-3)+4*y*(y-1)*(y-2)+2*y*(y-1) := by
  exact ReceiverTest.deviation y

theorem mismatch (d v : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hv : v ≤ 4/9+d^4+4*d^3+2*d^2) :
    v < 2 := by
  exact ReceiverTest.mismatch d v hd hd' hv

theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |mass μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |mass μ Y r - F r| ≤ |d| + ε + η := by
  exact ReceiverTest.transfer μ Y X F d ε η r hp hb hF hl

theorem poissonFit {V : Type} [Fintype V] (u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∑ i, u i = ∑ i, v i) (hp : 0 < ∑ i, u i) :
    let n : ℝ := Fintype.card V
    let N := ∑ i, u i
    let R := fun i => u i / n
    let S := fun j => v j / (N/n)
    let O := fun _ : V => (1 : ℝ)
    available u R ∧ available v S ∧ ∑ j, S j = n ∧
    (∀ r, available u r → objective u v r O ≤ objective u v R O) ∧
    (∀ r t, available u r → available v t → (∑ j, t j) = n →
      objective u v r t ≤ objective u v R S) ∧
    2 * (objective u v R S - objective u v R O) = ∑ j, D (N/n) (v j) := by
  exact ReceiverTest.poissonFit u v hu hv ht hp

theorem strictKernel (t : ℝ) (ht : 0 < t) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by
  exact ReceiverTest.strictKernel t ht

theorem poissonMean (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k) 1 ∧
    HasSum (fun k : ℕ => prob d k * D d k) (phi d) ∧
    Summable (fun k : ℕ => prob d k * Real.log (k+1)) ∧
    phi d = 2*d*((∑' k : ℕ, prob d k * Real.log (k+1)) - Real.log d) := by
  exact ReceiverTest.poissonMean d hd

theorem poissonEndpoints : phi (9/20) < 1 ∧ 1 < phi (1/2) := by
  exact ReceiverTest.poissonEndpoints

theorem poissonSlope :
    DifferentiableOn ℝ phi (Set.Ioi 0) ∧
    StrictAntiOn (fun d => d^2 * Real.exp d * deriv (fun t => (phi t - 1)/(2*t)) d)
      (Set.Ioi 0) := by
  exact ReceiverTest.poissonSlope

theorem poissonUnique :
    ∃ d : ℝ, 9/20 < d ∧ d < 1/2 ∧ phi d = 1 ∧ 0 < deriv phi d ∧
      (∀ x : ℝ, 0 < x → (phi x = 1 ↔ x = d)) ∧
      (∀ x : ℝ, 0 < x → x < d → phi x < 1) ∧
      (∀ x : ℝ, d < x → 1 < phi x) := by
  exact ReceiverTest.poissonUnique

theorem poissonVanish :
    (∀ d : ℝ, 0 < d → |(phi d - 1)/(2*d)| ≤ 1/(2*d)) ∧
    Filter.Tendsto (fun d => (phi d - 1)/(2*d)) Filter.atTop (nhds 0) := by
  exact ReceiverTest.poissonVanish

theorem poissonExpansion (d : ℝ) (hd : 0 < d) :
    |phi d - 1 - 1/(6*d)| ≤ 2/d^2 ∧
    |deriv phi d + 1/(6*d^2)| ≤ 8/d^3 := by
  exact ReceiverTest.poissonExpansion d hd

theorem poissonMismatch (d : ℝ) (hl : 9/20 ≤ d) (hu : d ≤ 1/2) :
    Summable (fun k : ℕ => prob d k * (D d k - 1)^2) ∧
    Summable (fun k : ℕ => prob d k * (D d k - phi d)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - phi d)^2) ≤
      (∑' k : ℕ, prob d k * (D d k - 1)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - 1)^2) < 2 := by
  exact ReceiverTest.poissonMismatch d hl hu

theorem normalDistance (P F G : ℝ → ℝ) (c a ε η : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : cdfError F (fun x => P (x-a)) ε) (hg : cdfError G P η) :
    cdfError F G (2*P (a/2)-1 + ε + η) ∧
    2*P (a/2)-1 - ε - η ≤ |F (a/2) - G (a/2)| := by
  exact ReceiverTest.normalDistance P F G c a ε η hc ha hs hp hf hg

theorem normalThreshold (P : ℝ → ℝ) (F G : ℕ → ℝ → ℝ) (c : ℝ)
    (a ε η : ℕ → ℝ) (hc : 0 < c) (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, P (-x) = 1 - P x)
    (hp : ∀ x, HasDerivAt P (c * Real.exp (-(x^2)/2)) x)
    (hf : ∀ n, cdfError (F n) (fun x => P (x-a n)) (ε n))
    (hg : ∀ n, cdfError (G n) P (η n))
    (he : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hn : Filter.Tendsto η Filter.atTop (nhds 0)) :
    (∀ δ > 0, ∀ᶠ n in Filter.atTop, cdfError (F n) (G n) δ) ↔
      Filter.Tendsto a Filter.atTop (nhds 0) := by
  exact ReceiverTest.normalThreshold P F G c a ε η hc ha hs hp hf hg he hn

theorem logBracket (x : ℝ) (hx : 0 ≤ x) :
    x - x^2/2 ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ x - x^2/2 + x^3/3 := by
  exact ReceiverTest.logBracket x hx

theorem correction {V : Type} [Fintype V] (w : V → V → ℝ) (a δ : ℝ)
    (ha : 0 ≤ a) (hua : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ δ) :
    |dyadGap w a - (∑ i, w i i) - off (fun i j => w i j ^ 2)/2 -
        (1-a) * off (fun i j => w i j * w j i) / 2| ≤
      12 * δ * off (fun i j => w i j ^ 2) := by
  exact ReceiverTest.correction w a δ ha hua hδ hδ' hw

theorem productSquares {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    (∑ i, ∑ j, (u i * v j / m)^2) =
      ((∑ i, (u i)^2)/m) * ((∑ j, (v j)^2)/m) := by
  exact ReceiverTest.productSquares u v m

theorem collisionGain {V : Type} [Fintype V] (v : V → ℕ) (μ : ℝ)
    (hn : 0 < Fintype.card V) (hp : 0 < ∑ i, v i) (hs : ∀ j, v j ≤ 2) :
    let n : ℝ := Fintype.card V
    let m := (∑ i, (v i : ℝ)) / n
    (∑ j, D m (v j)) - n * (2 * (μ - m * Real.log m)) =
      4 * Real.log 2 * (#{j | v j = 2} : ℝ) - 2 * n * μ := by
  exact ReceiverTest.collisionGain v μ hn hp hs

theorem loopless {V : Type} [Fintype V] (N q : ℝ) (t s : V → ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 1/4) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ q)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ q) (nt : ∑ i, t i = 1) (ns : ∑ i, s i = 1) :
    (∀ i, transport N t s i i = 0) ∧
    (∀ i, (∑ j, transport N t s i j) = N*t i) ∧
    (∀ j, (∑ i, transport N t s i j) = N*s j) ∧
    (∀ i j, 1 - 2*q ≤ redistribute t s i j ∧ redistribute t s i j ≤ 1 + 4*q) := by
  exact ReceiverTest.loopless N q t s hq hu ht hs nt ns

theorem compareFit {V : Type} [Fintype V] (u v : V → ℝ) (M : ℝ) (r t : V → ℝ) (a : ℝ) :
    likelihood u v M r t a =
      objective u v r t + M*Real.log a + dyadGap (fun i j => r i*t j) a ∧
    ((∀ i, 0 ≤ r i) → (∀ j, 0 ≤ t j) →
      objective u v r t ≤ likelihood u v M r t 1) := by
  exact ReceiverTest.compareFit u v M r t a

theorem entropy (z w h k b x y a : ℝ)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hu : z*h+w*k ≤ 1/2) (hm : b*(z*h) ≤ 1) (hn : b*(w*k) ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    let u := z*h
    let v := w*k
    u*Real.log x + v*Real.log y + b*u*v*Real.log a - Real.log (1+x+y+a*x*y) ≤
      u*Real.log z + v*Real.log w - z - w + penalty z w h k b := by
  exact ReceiverTest.entropy z w h k b x y a hz hw hh hk hb hu hm hn hx hy ha

theorem likelihoodUpper {V : Type} [Fintype V]
    (u v R S : V → ℝ) (H : V → V → ℝ) (b M : ℝ)
    (hr : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ S i) (hh : ∀ i j, 0 ≤ H i j)
    (hb : 0 ≤ b)
    (r t : V → ℝ) (a : ℝ) (hp : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    let z := fun i j => R i*S j
    let y := fun i j => z i j * H i j
    (∀ i, (∑ j, if i = j then 0 else y i j) = u i) →
    (∀ j, (∑ i, if i = j then 0 else y i j) = v j) →
    off (fun i j => b*y i j*y j i)/2 = M →
    (∀ i j, i ≠ j → y i j + y j i ≤ 1/2) →
    (∀ i j, i ≠ j → b*y i j ≤ 1) →
    likelihood u v M r t a ≤ objective u v R S + (∑ i, z i i) +
      off (fun i j => penalty (z i j) (z j i) (H i j) (H j i) b)/2 := by
  exact ReceiverTest.likelihoodUpper u v R S H b M hr hs hh hb r t a hp ht ha

theorem logDifference (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    2*x/(2-x) < -Real.log (1-x) := by
  exact ReceiverTest.logDifference x hx hu

open MeasureTheory ProbabilityTheory Filter Topology

theorem finiteGain {n : ℕ} (A : Digraph n) (hn : 0 < n) :
    0 ≤ receiverGain A ∧ receiverGain A ≤ 4*arcCount A*Real.log n + 2 := by
  exact ReceiverTest.finiteGain A hn

theorem degreeFormula (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hl : coupled x b P) (n : ℕ) :
    expectedDegree (P n) = off (fun i j => arcProb (x n i) (x n j) (b n)) / n := by
  exact ReceiverTest.degreeFormula x b P hl n

theorem degreeComparison (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      degree x n ≤ C * expectedDegree (P n) ∧ expectedDegree (P n) ≤ C * degree x n ∧
      |expectedDegree (P n) - degree x n| ≤ C * (degree x n + degree x n ^ 2) / n := by
  exact ReceiverTest.degreeComparison x b P hc hl

theorem devianceTaylor (y d : ℝ) (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ D d y ∧ D d y ≤ 2*(y-d)^2/d ∧ |D d y - (y-d)^2/d| ≤ 2*|y-d|^3/d^2 := by
  exact ReceiverTest.devianceTaylor y d hy hd

theorem varianceLimits :
    (∀ d, 0 < d → 0 < devianceVariance d) ∧ ContinuousOn devianceVariance (Set.Ioi 0) ∧
      Tendsto devianceVariance atTop (𝓝 2) := by
  exact ReceiverTest.varianceLimits

theorem chiNormal :
    Tendsto (fun n : ℕ => kolmogorov (fun t => chiCDF (n-1) (n + Real.sqrt n*t))
      (fun t => normalCDF (t/Real.sqrt 2))) atTop (𝓝 0) := by
  exact ReceiverTest.chiNormal

theorem independentNormal (m : ℕ → ℕ) (d : ℕ → ℝ) (v : ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ d i)
    (hv : 0 < v) (hl : Tendsto (fun i => devianceVariance (d i)) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y ≤ m i * phi (d i) + Real.sqrt (m i)*t})
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  exact ReceiverTest.independentNormal m d v hm hd hv hl

theorem receiverNormal (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov
      (fun t => receiverCDF (P (k i)) (k i * phi (degree x (k i)) + Real.sqrt (k i)*t))
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  exact ReceiverTest.receiverNormal x b P hc hl hq hs k hk hpos v hv hvar

theorem vanishingDegree (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P (k i)).real {ω | ε*k i < |receiverGain ω.1|}) atTop (𝓝 0) := by
  exact ReceiverTest.vanishingDegree x b P hc hl hs k hk hd ε hε

theorem receiverThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  exact ReceiverTest.receiverThreshold x b P hc hl hq hs

theorem criticalLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  exact ReceiverTest.criticalLaw x b P hc hl hq hs a ha hlim

theorem balanceForbidden {n : ℕ} (F : Fin n → Fin n → Prop)
    (u v : Fin n → ℝ) (T h : ℝ) (hh : 0 < h) (ht : 12*h ≤ T)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (su : ∑ i, u i = T) (sv : ∑ j, v j = T)
    (hf : ∀ i, (∑ j, if F i j then v j else 0) ≤ h)
    (hg : ∀ j, (∑ i, if F i j then u i else 0) ≤ h) :
    ∃ y : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, y i j = u i) ∧ (∀ j, ∑ i, y i j = v j) ∧
      (∀ i j, 0 ≤ y i j) ∧ (∀ i j, F i j → y i j = 0) ∧
      ∀ i j, ¬ F i j →
        |y i j - u i*v j/T| ≤ 4*h/T * (u i*v j/T) := by
  exact ReceiverTest.balanceForbidden F u v T h hh ht hu hv su sv hf hg

theorem fixedMutual {n : ℕ} (A : Digraph n) (hn : 0 < n) (Δ d : ℝ)
    (hΔ : validMargin A Δ) (hd : 0 < d) :
    |receiverGain A - poissonGain d (columnTotals A)| ≤
      48*((1+Δ)^2 + mutualCount A)*(1+Real.log n) := by
  exact ReceiverTest.fixedMutual A hn Δ d hΔ hd

theorem poissonCoupling (x : Odds) (b : ℕ → ℝ) (hc : comparable x b) :
    ∃ R : CellRows, (∀ n, IsProbabilityMeasure (R n)) ∧ cellBounds x b R := by
  exact ReceiverTest.poissonCoupling x b hc

theorem sparseEstimate (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R) :
    couplingEstimate x (aggregate R) := by
  exact ReceiverTest.sparseEstimate x b R hc hr

theorem graphThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  exact ReceiverTest.graphThreshold x b P hc hl hq

theorem graphCritical (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  exact ReceiverTest.graphCritical x b P hc hl hq a ha hlim

theorem cubicMoment {E S Ω : Type} [Fintype E] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : E → Ω → S)
    (p : E → S → ℝ) (H : E × S → E × S → ℝ) (a : ℝ)
    (hm : ∀ e, Measurable (X e)) (hi : iIndepFun X μ)
    (hl : ∀ e s, μ.real {ω | X e ω = s} = p e s)
    (hp : ∀ e s, 0 ≤ p e s) (h₁ : ∀ e, ∑ s, p e s = 1)
    (hs : ∀ i j, H i j = H j i) (hc : ∀ i e, ∑ s, p e s * H i (e,s) = 0)
    (hr : ∀ i k, (∑ j : E × S, p j.1 j.2 * H i j * H k j) = H i k)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : ∀ i j, |H i j| ≤ a) :
    let F := fun (i : E × S) (ω : Ω) => ∑ e, H i (e,X e ω)
    let V := fun ω => ∑ i : E × S, p i.1 i.2 * F i ω ^ 3
    let T := ∑ i : E × S, p i.1 i.2 * H i i
    (∫ ω, V ω ^ 2 ∂μ) ≤ 300 * (a*T) + (a*T)^2 := by
  exact ReceiverTest.Cubic.cubicMoment μ X p H a hm hi hl hp h₁ hs hc hr ha ha₁ hb

theorem scoreCharacteristic (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      ‖charFun ((P n).map (fun ω => (quadraticScore (x n) (b n) ω.1 - n)/Real.sqrt n)) t -
        charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t‖ ≤ C/Real.sqrt (degree x n) := by
  exact ReceiverTest.scoreCharacteristic x b P hc hl t

theorem columnCentering (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (∫ ω, (columnRemainder (x n) (b n) ω.1 - n*(phi (degree x n)-1))^2 ∂P n)
        ≤ C*n/Real.sqrt (degree x n) := by
  exact ReceiverTest.columnCentering x b P hc hl

theorem likelihoodExpansion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (P n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - quadraticScore (x n) (b n) ω.1 -
        columnRemainder (x n) (b n) ω.1|} < ε := by
  exact ReceiverTest.likelihoodExpansion x b P hc hl

theorem scoreBounds (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    scoreEstimates x b P := by
  exact ReceiverTest.scoreBounds x b P hc hl

theorem wilksCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  exact ReceiverTest.wilksCriterion x b P hc hl

theorem criticalWindow (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  exact ReceiverTest.criticalWindow x b P hc hl a ha hlim

theorem projectedMoments (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ))) (countMoment d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d) * ((k:ℝ)-d)) (d*deriv phi d) ∧
    HasSum (fun k : ℕ => prob d k * (D d k - phi d - deriv phi d*((k:ℝ)-d))^2)
      (projectedVariance d) ∧ 0 < projectedVariance d := by
  exact ReceiverTest.projectedMoments d hd

theorem projectedLimits :
    ContinuousOn (deriv phi) (Set.Ioi 0) ∧
    ContinuousOn projectedVariance (Set.Ioi 0) ∧
    Tendsto projectedVariance atTop (𝓝 2) ∧
    Tendsto (fun d => projectedVariance d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (8*(Real.log 2)^2)) ∧
    Tendsto (fun d => devianceVariance d / (d*(Real.log d)^2)) (𝓝[>] (0:ℝ)) (𝓝 4) ∧
    Tendsto (fun d => countMoment d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)) ∧
    Tendsto (fun d => deriv countMoment d / d) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.log 2)) := by
  exact ReceiverTest.projectedLimits

theorem poissonKnownNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hlim : Tendsto d atTop (𝓝 0))
    (hg : Tendsto (fun i => (m i:ℝ)*d i) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y - m i * phi (d i) ≤
        Real.sqrt (m i) * Real.sqrt (devianceVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by
  exact ReceiverTest.poissonKnownNormal m d hm hd hlim hg

theorem poissonProjectedNormal (m : ℕ → ℕ) (d : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∀ᶠ i in atTop, 0 < d i)
    (a : ℝ) (ha : 0 ≤ a) (hlim : Tendsto d atTop (𝓝 a))
    (hg : Tendsto (fun i => (m i:ℝ)*d i^2) atTop atTop) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonResidual (d i) Y ≤
        Real.sqrt (m i) * Real.sqrt (projectedVariance (d i)) * t})
      normalCDF) atTop (𝓝 0) := by
  exact ReceiverTest.poissonProjectedNormal m d hm hd a ha hlim hg

theorem isolateCorrection (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (A : Digraph n),
      1 ≤ η * arcCount A → arcCount A ≤ η * n → mutualCount A = 0 →
      incidenceExcess A ≤ η * arcCount A →
      ∀ d : ℝ, 0 < d → |receiverGain A - poissonGain d (columnTotals A) - 1| ≤ ε := by
  exact ReceiverTest.isolateCorrection ε hε

theorem matchingLimit (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Digraph n, arcCount A = k → incidenceExcess A = 0 →
      |pluginDiff A - matchingShift k| ≤ ε := by
  exact ReceiverTest.matchingLimit k ε hε

theorem knownCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | knownZ (degree x n) ω.1 ≤ t})
      normalCDF) atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n) atTop atTop := by
  exact ReceiverTest.knownCriterion x b P hc hl

theorem pluginCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop atTop := by
  exact ReceiverTest.pluginCriterion x b P hc hl

theorem collisionLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hN : Tendsto (fun n : ℕ => n * degree x n) atTop atTop)
    (hh : Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  exact ReceiverTest.collisionLaw x b P hc hl a ha hN hh

theorem matchingLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hh : Tendsto (fun n : ℕ => n * degree x n) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure a.toNNReal).map matchingShift, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  exact ReceiverTest.matchingLaw x b P hc hl a ha hh

end ReceiverTestChallenge
