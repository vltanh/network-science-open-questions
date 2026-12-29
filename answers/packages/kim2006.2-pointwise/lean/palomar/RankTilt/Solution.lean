module

public import RankTilt.Comparison
public import RankTilt.Moments
public import RankTilt.Linearization
public import RankTilt.Critical
public import RankTilt.Normalizer
public import RankTilt.Live
public import RankTilt.Displacement
public import RankTilt.ComparisonLocal
public import RankTilt.Sensitivity
public import RankTilt.LocalDrift
public import RankTilt.Likelihood
public import RankTilt.BulkLimit
public import RankTilt.OuterForm
public import RankTilt.FixedSize
public import RankTilt.RawMoment
public import RankTilt.Weighted
public import RankTilt.MomentTime
public import RankTilt.SmoothLaw
public import RankTilt.Exterior
public import RankTilt.FarMoments
public import RankTilt.RateErrors
public import RankTilt.DegreeSample
public import RankTilt.Bracket

public section
open Finset
open RankTilt
open scoped Classical

namespace RankTiltChallenge

theorem product {V I : Type} [Fintype V] (s : Finset I)
    (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by
  exact RankTilt.product s w y a h

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  exact RankTilt.difference σ τ w F hs ht

theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by
  exact RankTilt.increment x y h

theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by
  exact RankTilt.corners x y z w hy hz hw

theorem centered (p x y z : ℝ) :
    (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by
  exact RankTilt.centered p x y z

theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D)
    (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by
  exact RankTilt.cover s g D R hg hD hR

theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by
  exact RankTilt.normalize w u C hu hC h x

theorem rankMoment {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ (U : Finset I) (a : I → V), (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i, (1 + y i (label x i))) ≤
      Real.exp (K * ∑ i, ∑ v, y i v) := by
  exact RankTilt.rankMoment label w y K hk hy h

theorem assignmentBound {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    [Nonempty Ω] [Nonempty V] (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ)
    (hk : 0 < K)
    (h : ∀ (U : Finset I), U.Nonempty → ∀ a : I → V,
      exchanges D label F K (assigned label U a) U.card)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card := by
  exact RankTilt.assignmentBound D label F K hk h b hb U a

theorem centeredTests {I : Type} [Fintype I] (X : I → ℝ) (p : ℝ)
    (h : ∑ i, X i = (Fintype.card I : ℝ) * p) (e f : I) (z : ℝ) :
    (∑ i, ∑ j, (X e-X i)*(X f-X j)*z) =
      (Fintype.card I : ℝ)^2 * (X e-p)*(X f-p)*z := by
  exact RankTilt.centeredTests X p h e f z

theorem exponentialError (x y : ℝ) :
    |Real.exp y - Real.exp x - (y-x)*Real.exp x| ≤
      (y-x)^2 * (Real.exp y + Real.exp x) := by
  exact RankTilt.exponentialError x y

theorem mixedEstimate {Ω : Type} [Fintype Ω] [Nonempty Ω] (σ τ : Equiv.Perm Ω)
    (F B R : Ω → ℝ) (b : ℝ)
    (hs : ∀ x, B (σ x) = -B x) (ht : ∀ x, B (τ x) = -B x)
    (hr : ∀ x, R (σ x) = R x ∧ R (τ x) = R x)
    (h : ∀ x, |F (σ x) - F x| ≤ R x ∧ |F (τ x) - F x| ≤ R x ∧
      |F (σ (τ x)) - F x| ≤ R x) :
    |4 * mean F b B - b * mean F b (fun x => B x * mixed σ τ F x)| ≤
      6*b^2 * mean F b (fun x => |B x| * R x ^ 2) := by
  exact RankTilt.mixedEstimate σ τ F B R b hs ht hr h

theorem integrateDrift {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (L V ε : ℝ)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) 1, |mean F b F - (L+b*V)| ≤ ε) :
    |Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) - (L + V/2)| ≤ ε := by
  exact RankTilt.integrateDrift F L V ε h

theorem seriesDerivative (k : ℕ) (z : ℝ) :
    HasDerivAt (series k) (series (k+1) z) z := by
  exact RankTilt.seriesDerivative k z

theorem seriesBounds (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ series 0 z ∧ Real.log (series 0 z) ≤ min z (2 * Real.sqrt z) := by
  exact RankTilt.seriesBounds z hz

theorem degreeMeanBounds (z : ℝ) (hz : 0 < z) :
    0 < degreeMean z ∧ degreeMean z ^ 2 < z ∧ z ≤ degreeMean z * (degreeMean z + 1) := by
  exact RankTilt.degreeMeanBounds z hz

theorem criticalPoint :
    ∃! z : ℝ, 0 < z ∧ 3 * degreeMean z = 2 * Real.log (series 0 z) := by
  exact RankTilt.criticalPoint

theorem variational (u : ℝ) (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 < multiplier u ∧
    (∀ θ : ℝ, 0 < θ → ∃ z : ℝ, 0 < z ∧ rate θ z ≤ -2 * Real.log (multiplier u)) ∧
    (∀ z : ℝ, 0 < z → -2 * Real.log (multiplier u) ≤ rate (degreeMean u) z) := by
  exact RankTilt.variational u hu hc

theorem subcritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    c < multiplier u ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, 0 < θ →
      ∃ z : ℝ, 0 < z ∧ 2 * Real.log c + rate θ z ≤ -ε := by
  exact RankTilt.subcritical u c hu hc h

theorem supercritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    multiplier u < c ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 < z →
      ε ≤ 2 * Real.log c + rate θ z := by
  exact RankTilt.supercritical u c hu hc h

theorem independentRanks (m s t : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) (ht : t ≤ m) :
    (∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, ∑ l ∈ range m,
      swapTest s i j k l * swapTest t i j k l) =
    4 * (m : ℝ)^4 * covariance m s t ^ 2 := by
  exact RankTilt.independentRanks m s t hm hs ht

theorem kernelSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)) = (1-1/(m : ℝ)^2)/12 := by
  exact RankTilt.kernelSum m hm

theorem kernelRemainder (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)^2) ≤ 2 / (m : ℝ) := by
  exact RankTilt.kernelRemainder m hm

theorem gainBounds (x : ℝ) (h : 0 ≤ x) (hx : x < 1) :
    0 ≤ gain x ∧ gain x ≤ -Real.log (1-x) ∧ gain x ≤ 4*x := by
  exact RankTilt.gainBounds x h hx

theorem gainRemainder (x z : ℝ) :
    0 ≤ gain x - gain z - gainSlope z * (x-z) ∧
      gain x - gain z - gainSlope z * (x-z) ≤ 16 * (x-z)^2 := by
  exact RankTilt.gainRemainder x z

theorem gainMixed (x y z w R : ℝ) (hx : 0 ≤ x)
    (hy : |y-x| ≤ R) (hz : |z-x| ≤ R) (hw : |w-x| ≤ R) :
    |gain x - gain y - gain z + gain w - (x-y-z+w)| ≤
      4*x*|x-y-z+w| + 48*R^2 := by
  exact RankTilt.gainMixed x y z w R hx hy hz hw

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
      ∑ t ∈ Icc 1 m, stepError m t ℓ a W (z t) (V t) (R t) (S t) := by
  exact RankTilt.normalizer m hm ℓ a W v P Q C z V R S hz hdelta hvar hpair hrest

theorem pinBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    [Nonempty (I ≃ V)] (F : (I ≃ V) → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hd : displacementCost F C) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (U : Finset I) (a : I → V) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted F b π) ≤
      pinFactor C (Fintype.card I) ^ U.card := by
  exact RankTilt.pinBound F C hc hd b hb U a

theorem liveBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (J B : Finset V) (a : V → I) (hj : Disjoint J B) :
    (∑ π ∈ livePinned T J B a, w π) ≤ K^J.card * (T.card * K)^B.card := by
  exact RankTilt.liveBound w K hk h T J B a hj

theorem starBound {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hw : ∀ π, 0 ≤ w π) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (H : V → Finset V) (D k : ℕ) (hD : ∀ v, (H v).card ≤ D) :
    (∑ π ∈ star T H k, w π) ≤
      T.card * (2:ℝ)^T.card * (Fintype.card V * K) * (D*K)^k := by
  exact RankTilt.starBound w K hw hk h T H D k hD

theorem displacementEstimate {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D) :
    displacementCost (orderGain m r R Δ) 200 := by
  exact RankTilt.displacementEstimate m r D hm R hr H Δ charge h hs

theorem prescribedRanks {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted (orderGain m r R Δ) b π) ≤
      pinFactor 200 m ^ U.card := by
  exact RankTilt.prescribedRanks m r D hm R hr H Δ charge h hs b hb U a

theorem highDeficit {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (t k : ℕ) (ht : t ≤ m) :
    (∑ π ∈ univ.filter (fun π : I ≃ V => 2*(t:ℝ)*k < Δ (sites R π t)),
        tilted (orderGain m r R Δ) b π) ≤
      t * (2:ℝ)^t * (m * pinFactor 200 m) * (D * pinFactor 200 m)^k := by
  exact RankTilt.highDeficit m r D hm R hr H Δ charge h hs b hb t k ht

theorem rankCosts {V : Type} [Fintype V] {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (ht : t ≤ m) :
    (∑ i, rankCost π i) = m ∧ (∑ i, rankCost π i ^ 2) ≤ 2 * (m:ℝ) ∧
    (∑ i, present π t i * rankCost π i ^ 2) ≤
      4 * (t:ℝ) * (1 + harmonicTail m t ^ 2) := by
  exact RankTilt.rankCosts π t ht

theorem pairOscillation {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      2*a*D * ∑ i ∈ U, rankCost π i := by
  exact RankTilt.pairOscillation h ha U σ hs π

theorem pairExchange {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ} {H : V → Finset V}
    (h : pairModel D H) (a : ℝ) (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j)
    (h₃ : e ≠ f) (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) (π : Fin m ≃ V) :
    mixed (relabel m (Equiv.swap e i)) (relabel m (Equiv.swap f j))
        (pairExponent m H a) π =
      -a * crossSign H e i f j * ∑ t ∈ Ioc 0 m, signedTest e i f j t π / t := by
  exact RankTilt.pairExchange h a e i f j h₁ h₂ h₃ h₄ h₅ h₆ π

theorem exteriorCost {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (i : V) (hi : i ∉ U) (f : Fin m → ℝ) (hf : ∀ r, 0 ≤ f r) :
    mean (pairExponent m H a) b (fun π => g π * f (π.symm i)) ≤
      6 * ((∑ r, f r)/(m:ℝ)) * mean (pairExponent m H a) b g := by
  exact RankTilt.exteriorCost h hr hb U hu g hg hp i hi f hf

theorem localComparison {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) :
    |mean (pairExponent m H a) b g - mean (pairExponent m H a) 0 g| ≤
      100 * a * D * mean (pairExponent m H a) b
        (fun π => |g π| * (1 + ∑ i ∈ U, rankCost π i)) := by
  exact RankTilt.localComparison h hr hb U hu g hg

theorem pairCorrelation {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (t : ℕ) (ht : t ≤ m) (e f : V) (he : e ∉ U) (hf : f ∉ U) (hne : e ≠ f) :
    let F := pairExponent m H a
    |mean F b (fun π => g π * (centredSite π t e * centredSite π t f))| ≤
      2000 * pairNoise m D a * mean F b g := by
  exact RankTilt.pairCorrelation h hr hb U hu g hg hp t ht e f he hf hne

theorem pairSensitivity {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    oscillation H a U (relabel m σ π) = oscillation H a U π ∧
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      oscillation H a U π := by
  exact RankTilt.pairSensitivity h ha U σ hs π

theorem pairSensitivityMoment {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) :
    let F := pairExponent m H a
    mean F b (fun π => g π * oscillation H a U π ^ 2) ≤
      3000000 * pairVariance m D a *
        mean F b (fun π => g π * ∑ i ∈ U, rankCost π i ^ 2) := by
  exact RankTilt.pairSensitivityMoment h hr hb U hu g hg hp

theorem uniformKernel {V : Type} [Fintype V] {m : ℕ} [Nonempty (Fin m ≃ V)]
    (F : (Fin m ≃ V) → ℝ) (hm : 0 < m) (s t : ℕ) (hs : s ≤ m) (ht : t ≤ m)
    (e i f j : V) (h₁ : e ≠ i) (h₂ : f ≠ j) (h₃ : e ≠ f)
    (h₄ : e ≠ j) (h₅ : i ≠ f) (h₆ : i ≠ j) :
    |mean F 0 (fun π => signedTest e i f j t π * signedTest e i f j s π) -
      4 * covariance m s t ^ 2| ≤ 100 * ((t:ℝ)/m) / m := by
  exact RankTilt.uniformKernel F hm s t hs ht e i f j h₁ h₂ h₃ h₄ h₅ h₆

theorem pairDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m) (e f : V) (hne : e ≠ f) :
    |mean (pairExponent m H a) b (fun π => centredSite π t e * centredSite π t f) +
      b*a*tie H e f*kernel m t| ≤ ((t:ℝ)/m)^2 * pairError m D t a := by
  exact RankTilt.pairDrift h hr hb t ht e f hne

theorem tripleDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m)
    (e f g : V) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    |mean (pairExponent m H a) b
      (fun π => centredSite π t e * centredSite π t f * centredSite π t g)| ≤
        ((t:ℝ)/m)^3 * pairError m D t a := by
  exact RankTilt.tripleDrift h hr hb t ht e f g hef heg hfg

theorem obstructionExpansion {V : Type} [Fintype V] {m ℓ t : ℕ} {H L R : V → Finset V}
    (h : pairSplit ℓ H L R) (hm : 0 < m) (ht : t ≤ m) (π : Fin m ≃ V) :
    let p := (t:ℝ)/m
    obstruction H L R t π =
      m*ℓ*p^2 + m*(1-p)*(ℓ:ℝ)^2*p^2 +
        (1-2*ℓ*p)*pairComponent H t π +
        (1-p)*outerComponent L R t π - tripleComponent L R t π := by
  exact RankTilt.obstructionExpansion h hm ht π

theorem pairErrorSum (m ℓ : ℕ) :
    (∑ t ∈ Ioc 0 m, pairError m (2*ℓ) t ((ℓ:ℝ)/m)) ≤ pairBudget m ℓ := by
  exact RankTilt.pairErrorSum m ℓ

theorem pairLaw {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H L R : V → Finset V} (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (z : ℕ → ℝ)
    (hz : ∀ t ∈ Ioc 0 m, z t ≤ 3/4 ∧
      mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z t)
    (hv : ∀ t ∈ Ioc 0 m, ∀ π : Fin m ≃ V, obstructionRatio H L R t π < 1) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + pairCorrection m ℓ ≤
      Real.log ((∑ π : Fin m ≃ V, Real.exp
        (∑ t ∈ Ioc 0 m, -Real.log (1-obstructionRatio H L R t π))) /
          Fintype.card (Fin m ≃ V)) := by
  exact RankTilt.pairLaw h hr z hz hv

theorem pairCorrectionBound (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    (d:ℝ)^2/(12*n) + 200*ρ*(1+harmonicTail m 0) + 10*d*ρ^2 ≤
      pairCorrection m (d-1) + bulkError n d m := by
  exact RankTilt.pairCorrectionBound n d m hd hs he

open Filter Topology in
theorem bulkAtScale (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k) (C : ℝ)
    (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C) :
    (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧
    ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      bulkError (n k) (d k) (m k) ≤
        1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε := by
  exact RankTilt.bulkAtScale n d m hn hd C hs

open Filter Topology in
theorem bulkLimit (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (hs : Tendsto (fun k => (d k:ℝ)^3/(n k:ℝ)^2) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧
    Tendsto (fun k => bulkError (n k) (d k) (m k)) atTop (𝓝 0) := by
  exact RankTilt.bulkLimit n d m hn hd hs

theorem bernLinear {V : Type} [DecidableEq V] {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset V) (a : V → ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1) :
    bern p I (fun S => Real.exp (∑ i ∈ I, a i * bit p S i)) ≤
      Real.exp (2*p * ∑ i ∈ I, a i^2) := by
  exact RankTilt.bernLinear hp I a ha

theorem quadraticBound {V : Type} [Fintype V] [DecidableEq V]
    {M B : V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hb : ∀ i j, |B i j| ≤ M i j) (hr : quadRegime A D K p b)
    (I : Finset V) :
    bern p I (fun S => if tame M p K I S then Real.exp (b * quadForm B p I S) else 0) ≤
      Real.exp (256*b^2*p^2*A*D*Fintype.card V) := by
  exact RankTilt.quadraticBound h hb hr I

theorem outerBound {V : Type} [Fintype V] [DecidableEq V]
    {M : V → V → ℝ} {W : V → V → V → ℝ} {A D K p b : ℝ} (h : boundedMatrix M A D)
    (hw : outerMatrix M W) (hr : quadRegime A D K p (8*b)) :
    bern p univ (fun S => if tame M p K univ S then Real.exp (b * outerForm W p S) else 0) ≤
      Real.exp (256*(8*b)^2*p^2*A*D*Fintype.card V) := by
  exact RankTilt.outerBound h hw hr

theorem subsetConditioning {V : Type} [Fintype V] {m t : ℕ} (hm : 0 < m)
    (hc : Fintype.card V = m) (ht : t ≤ m) (g : Finset V → ℝ) (hg : ∀ S, 0 ≤ g S) :
    (∑ S ∈ powersetCard t univ, g S) / (m.choose t : ℝ) ≤
      (m+1:ℝ) * bern ((t:ℝ)/m) univ g := by
  exact RankTilt.subsetConditioning hm hc ht g hg
theorem rawPairMoment {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {c : ℝ} (h : pairModel (2*ℓ) H)
    (hc : c ∈ Set.Icc (0:ℝ) 2) (hr : pairRegime m (2*ℓ) (c*((ℓ:ℝ)/m))) :
    |Real.log ((∑ π : Fin m ≃ V, Real.exp (rawPairs m H (c*((ℓ:ℝ)/m)) π)) /
        Fintype.card (Fin m ≃ V)) -
      c^2 * ((ℓ:ℝ)^3/m) * (1-1/(m:ℝ)^2)/24| ≤
        32 * ((ℓ:ℝ)^2/m) * pairBudget m ℓ := by
  exact RankTilt.rawPairMoment h hc hr

theorem weightedTransfer {Ω J : Type} [Fintype Ω] [Nonempty Ω]
    (F D : Ω → ℝ) (T : Finset J) (R : J → Ω → ℝ) (W : Ω → Prop)
    (u : ℝ) (w : J → ℝ) (A B L δ : ℝ) (hu : 0 ≤ u) (hw : ∀ j ∈ T, 0 ≤ w j)
    (hs : u + ∑ j ∈ T, w j = 1) (hδ : δ < 1)
    (hW : 1 - δ ≤ mean F 1 (fun x => if W x then 1 else 0))
    (hD : mean F 0 (fun x => Real.exp (D x)) ≤ Real.exp A)
    (hR : ∀ j ∈ T, mean F 0 (fun x => if W x then Real.exp (R j x) else 0) ≤ Real.exp B)
    (hF : ∀ x, W x → F x ≤ L + u*D x + ∑ j ∈ T, w j * R j x) :
    Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) ≤
      L + u*A + (1-u)*B - Real.log (1-δ) := by
  exact RankTilt.weightedTransfer F D T R W u w A B L δ hu hw hs hδ hW hD hR hF

theorem controlledMass {V : Type} [Fintype V] {m ℓ D h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J : V → Finset V} {F : (Fin m ≃ V) → ℝ} (hm : 0 < m) (hh : h ≤ m)
    (hH : pairModel (2*ℓ) H) (hJ : ∀ i, (J i).card ≤ D) (hf : pinned F) :
    1 - exceptional m D h ≤ mean F 1
      (fun π => if controlled ℓ D h H J π then 1 else 0) := by
  exact RankTilt.controlledMass hm hh hH hJ hf

theorem oneMoment {V : Type} [Fintype V] {m ℓ D h t : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {x y E : ℝ} (hm : 0 < m) (ht : t ∈ Ioc 0 m)
    (hH : pairSplit ℓ H L R) (hJ : contactModel D J L R)
    (hu : liveUniform m V) (hr : momentRegime m ℓ D t x y E)
    (F : (Fin m ≃ V) → ℝ) :
    mean F 0 (fun π => if controlled ℓ D h H J π then
      Real.exp (x*|pairComponent H t π| + y*|gated L R t π|) else 0) ≤
        4*((m:ℝ)+1)*Real.exp E := by
  exact RankTilt.oneMoment hm ht hH hJ hu hr F

theorem smoothUpper {V : Type} [Fintype V] {m ℓ D k r h : ℕ} [Nonempty (Fin m ≃ V)]
    {H J L R : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {z : ℕ → ℝ} {ρ c u E : ℝ} (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hs : smoothRegime m ℓ D k r h c u E) :
    Real.log ((∑ π : Fin m ≃ V, Real.exp (orderGain m k (block m) Δ π)) /
        Fintype.card (Fin m ≃ V)) ≤
      (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + smoothCorrection m ℓ D k r h ρ c u E := by
  exact RankTilt.smoothUpper hd hs

theorem truncatedPairLaw {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H L R : V → Finset V} (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (z : ℕ → ℝ)
    (hz : ∀ t ∈ Ioc 0 m, z t ≤ 3/4 ∧
      mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z t) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + pairCorrection m ℓ ≤
      Real.log ((∑ π : Fin m ≃ V, Real.exp
        (∑ t ∈ Ioc 0 m, gain (obstructionRatio H L R t π))) /
          Fintype.card (Fin m ≃ V)) := by
  exact RankTilt.truncatedPairLaw h hr z hz

theorem trimmedLower {Ω : Type} [Fintype Ω] [Nonempty Ω] {m k : ℕ} (hk : k ≤ m)
    (v : ℕ → Ω → ℝ) (z : ℕ → ℝ)
    (hz : ∀ t ∈ Ioc 0 m, 0 ≤ z t ∧ z t ≤ 3/4 ∧ mean (fun _ => 0) 0 (v t) = z t) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) - 4*k ≤
      Real.log ((∑ π, Real.exp (∑ t ∈ Ioc k m, gain (v t π))) /
        Fintype.card Ω) := by
  exact RankTilt.trimmedLower hk v z hz

theorem levelTail {V : Type} [Fintype V] {m D t : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {F : (Fin m ≃ V) → ℝ} (hd : interactionModel D H Δ charge) (hp : pinned F)
    (ht : t ∈ Ioc 0 m) {α : ℝ} (ha : 0 < α) :
    mean F 1 (fun π => if α < level Δ π t then 1 else 0) ≤ levelCost m D t α := by
  exact RankTilt.levelTail hd hp ht ha

theorem shortOrders {V : Type} [Fintype V] {m D k j : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    (hd : terminalModel D H Δ charge) (hp : sparse m k D) (hm : 0 < m) (hj : j ≤ m)
    {L α : ℝ} (hL : 1 ≤ L) (ha : α ∈ Set.Ioc (0:ℝ) (1/2)) :
    (∑ π : Fin m ≃ V, if moderate Δ j L π then
        Real.exp (∑ t ∈ Ioc 0 m, stepLog Δ π t) else 0) ≤
      partition (orderGain m k (block m) Δ) 1 * shortCost m D k j L α := by
  exact RankTilt.shortOrders hd hp hm hj hL ha

theorem exteriorAssignment {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (a : Fin m → V) :
    (∑ π ∈ assigned (fun σ : Fin m ≃ V => σ) (block m q) a, exteriorWeight Δ q L π) ≤
      partition (orderGain m k (block m) Δ) 1 * moveCost m D k q L α γ δ τ := by
  exact RankTilt.exteriorAssignment hd hs a

theorem exteriorFiber {V : Type} [Fintype V] {m D k q : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    {L α γ δ τ : ℝ} (hd : terminalModel D H Δ charge) (hs : moveRegime m D k q L α γ δ τ)
    (I : Finset V) (hi : I.card = q) :
    (∑ π ∈ univ.filter (fun π : Fin m ≃ V => sites (block m) π q = I),
        exteriorWeight Δ q L π) ≤
      q.factorial * (partition (orderGain m k (block m) Δ) 1 *
        moveCost m D k q L α γ δ τ) := by
  exact RankTilt.exteriorFiber hd hs I hi

open Filter Topology

theorem pointScales (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (sparsityScale (n i) (d i))) atTop atTop ∧
    ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      pointData (n i) (d i) (m i) (initialCut (n i) (d i) (m i)) (terminalCut (n i))
        (Real.log y) y (sizeScale (n i)) := by
  exact RankTilt.pointScales n d m hn hd hx

theorem terminalScales {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let D := 2*d*(d+1)
    j ≤ m ∧ sparse m k D ∧
      ∀ q ∈ Ioc j (min (4*D) m),
        moveRegime m D k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2) := by
  exact RankTilt.terminalScales h

theorem shortScale {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let A := shortCost m (2*d*(d+1)) k j (3*s) (1/s^5)
    A ≤ Real.exp (3*s*k + b^6) ∧
      ((d:ℝ)^2/n ≤ s → k = 0 ∧ A ≤ (1+1/s)^2) := by
  exact RankTilt.shortScale h

theorem moveScale {n d m k j q : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hi : innerProduct m q ≤ (4:ℝ)^q) :
    let W := moveCost m (2*d*(d+1)) k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
    0 < W ∧ Real.log W + q*Real.log m ≤ 3*s*k + q*(2*Real.log 2 + 10/s) := by
  exact RankTilt.moveScale h hq hi

theorem terminalLoss {n d m k j q : ℕ} {s y b z : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hz : 0 < z) (hu : z ≤ (2*(q:ℝ)/d)*(2*(q:ℝ)/d+1)) :
    let a := outerParameter n d z
    let r := ⌈2*(q:ℝ)*Real.exp (-(3*s))⌉₊
    0 < a ∧ a ≤ z ∧ 1 + 2*Real.log (2*q) + Real.log n + r*Real.log (z/a) +
      Real.log (series 0 z) + n*Real.log (series 0 a) ≤ 90*q/s := by
  exact RankTilt.terminalLoss h hq hz hu

theorem smoothRoot {n d m j : ℕ} {s y b : ℝ} (h : pointData n d m 0 j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) :
    ∃ (r : ℕ) (c u : ℝ), smoothRegime m (d-1) (2*d*(d+1)) 0 r r c u 1 ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) 0 r r ((d:ℝ)/(n-1:ℝ)) c u 1 ≤
      10*bulkError n d m + 10/s := by
  exact RankTilt.smoothRoot h hd hs

theorem smoothFar {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2) :
    ∃ (r : ℕ) (E : ℝ), smoothRegime m (d-1) (2*d*(d+1)) k r 0 0 0 E ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) k r 0 ((d:ℝ)/(n-1:ℝ)) 0 0 E ≤
      b^20 + y^8*((d:ℝ)^2/n) := by
  exact RankTilt.smoothFar h hd hs

theorem stationaryProfile {θ : ℝ} (hθ : 0 < θ) :
    ∃ z : ℝ, 0 < z ∧ degreeMean z = θ ∧ profile θ = rate θ z := by
  exact RankTilt.stationaryProfile hθ

theorem extremeSign (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 ≤ extremeRate c ∧ extremeRate c ≤ 2*c^2 ∧
      (extremeRate c = 0 ↔ c ≤ multiplier u) ∧
      (0 < extremeRate c ↔ multiplier u < c) := by
  exact RankTilt.extremeSign u c hu hc h

theorem rootExponent {n d q : ℕ} {s c : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hs : 0 < s) (hc : 0 < c) (hx : sizeError n d s c ≤ 1) :
    let θ := 2*(q:ℝ)/d
    ∃ z : ℝ, 0 < z ∧ z ≤ θ*(θ+1) ∧
      q*(Real.log ((d:ℝ)^2/n)+rate θ z+100/s) ≤
      d*(extremeRate c + degreeCut c*sizeError n d s c) := by
  exact RankTilt.rootExponent hd hq hs hc hx

theorem growingExponent {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) (hq : 0 < q) (s : ℝ) :
    let θ := 2*(q:ℝ)/d
    q*(Real.log ((d:ℝ)^2/n)+rate θ (θ^2)+100/s) ≤
      2*Real.exp (100/s)*largeRate n d := by
  exact RankTilt.growingExponent hn hd hq s

theorem growingErrors {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hs : n ≤ d^2) :
    2*(b^20+y^8*((d:ℝ)^2/n)) + 4*k + 3*s*k + b^6 + b + 1 ≤
      (1/s)*largeRate n d := by
  exact RankTilt.growingErrors h hs

theorem rootApproach (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      let b := sizeScale (n i)
      let s := Real.log y
      pointData (n i) (d i) (m i) 0 (terminalCut (n i)) s y b ∧
      2 ≤ d i ∧ b^8 ≤ d i ∧ (d i:ℝ)^2/n i ≤ s ∧
      200*((d i:ℝ)-1)^2 * harmonicTail (m i) 0 ≤ m i ∧
      bulkError (n i) (d i) (m i) ≤ 1 ∧ sizeError (n i) (d i) s c ≤ 1 ∧
      degreeCut c*sizeError (n i) (d i) s c + 1/s ≤ ε := by
  exact RankTilt.rootApproach n d m hn hd c hc hx

theorem typicalProfiles (z : ℝ) (hz : 0 < z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (D : Finset V) (d : ℕ),
        D.card = d → 1 ≤ d →
        ∃ T : Finset (V → ℕ),
          (∀ j ∈ T, (∀ v, v ∉ D → j v = 0) ∧ Even (∑ v,j v) ∧ degreeEnergy z d j ≤ C*d) ∧
          c*(series 0 z)^d ≤ ∑ j ∈ T, degreeMass z j := by
  exact RankTilt.typicalProfiles z hz

theorem criticalOptimization :
    ∃ u : ℝ, (0 < u ∧ 3*degreeMean u = 2*Real.log (series 0 u)) ∧
      (∀ z : ℝ, 0 < z ∧ 3*degreeMean z = 2*Real.log (series 0 z) → z = u) ∧
      sSup (profile '' Set.Ioi 0) = -2*Real.log (multiplier u) ∧
      profile (degreeMean u) = -2*Real.log (multiplier u) ∧
      rate (degreeMean u) u = -2*Real.log (multiplier u) := by
  exact RankTilt.criticalOptimization

theorem criticalBracket {u : ℝ} (hu : 0 < u)
    (hc : 3*degreeMean u = 2*Real.log (series 0 u)) :
    7.085552745 < u ∧ u < 7.085552747 ∧
      0.95481750 < multiplier u ∧ multiplier u < 0.95481752 := by
  exact RankTilt.criticalBracket hu hc

end RankTiltChallenge
