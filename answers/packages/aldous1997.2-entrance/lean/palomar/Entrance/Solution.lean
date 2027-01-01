module

public import Entrance.MarkedExcursions

public section
open Finset
open Entrance
open scoped Classical

namespace EntranceChallenge

theorem queueIdentity (I : Type) [Fintype I] (y a : I → ℝ) (s q : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : 0 ≤ s) (hq : 0 < q) :
    ∃ n ≤ Fintype.card I + 1,
      work y a (horizon y a s q n) - q * horizon y a s q n = -s ∧
      IsLeast {u : ℝ | 0 ≤ u ∧ work y a u - q * u ≤ -s} (horizon y a s q n) := by
  exact Entrance.queueIdentity I y a s q hy hs hq

theorem curvature (I : Type) [Fintype I] (y : I → ℝ) (q : ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    size y ≤ 4 * (2 * drift y q 1 - drift y q 2) := by
  exact Entrance.curvature I y q hy

theorem driftTest (I : Type) [Fintype I] (y : I → ℝ) (q u e K : ℝ)
    (hy : ∀ i, 0 ≤ y i) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hu : 1/2 ≤ u) (hv : u ≤ 1)
    (hd : drift y q u ≤ e) (ht : -K-e ≤ drift y q 2) :
    |drift y q 1| + size y ≤ 5*K + 22*e := by
  exact Entrance.driftTest I y q u e K hy he hk hu hv hd ht

theorem scaleBound (I : Type) [Fintype I] (y : I → ℝ) (q M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : size y ≤ M) :
    (∑ i, (y i)^3) ≤ (1+M)^2*M ∧
    0 ≤ (∑ i, (y i)^2) - q - drift y q 1 ∧
    (∑ i, (y i)^2) - q - drift y q 1 ≤ ∑ i, (y i)^3 := by
  exact Entrance.scaleBound I y q M hy hs

theorem squareBudget (c : ℕ → ℝ) (τ t K : ℝ)
    (h : ∀ n (v : ℝ), 1 ≤ v →
      v * (squareSum c n - (τ-t)) ≤ K + ∑ i ∈ range n, c i) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ-t := by
  exact Entrance.squareBudget c τ t K h

theorem identify (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (hC : C ≤ τ-t)
    (hb : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 →
      (τ-t-C)*u + (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : μ (late B M T) ≠ 0)
    (hi : MeasureTheory.Integrable M μ) (hj : MeasureTheory.Integrable N μ)
    (he : MeasureTheory.integral μ N = MeasureTheory.integral μ M) :
    τ = t ∧ ∀ i, c i = 0 := by
  exact Entrance.identify Ω μ B R M N T c τ t C hc hm hcS hC hb hr hn hp hi hj he

theorem inputLimits (q s z m : ℕ → ℝ) (t : ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, 0 < s n)
    (hu : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto (fun n => (q n)^2 * s n - q n) Filter.atTop (nhds t))
    (hc : Filter.Tendsto (fun n => (q n)^3 * z n) Filter.atTop (nhds 1))
    (hm : Filter.Tendsto (fun n => q n * m n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => z n / (s n)^3) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => q n - 1 / s n) Filter.atTop (nhds t) ∧
    Filter.Tendsto (fun n => m n / s n) Filter.atTop (nhds 0) := by
  exact Entrance.inputLimits q s z m t hq hs hu hd hc hm

open Filter Topology MeasureTheory

theorem queueBounds (I : Type) [Fintype I] (x : I → ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → I → ℝ) (Y : Ω → ℝ) (s q : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 0 < s) (hq : 0 < q) (hm : Measurable Y)
    (here : ∀ ω, IsLeast {w : ℝ | 0 ≤ w ∧
      work (fun i => q*x i) (a ω) w - q*w ≤ -s} (s/q + Y ω))
    (hclock : ∀ w : ℝ, 0 ≤ w → ∀ S, μ.real {ω | marked (a ω) w = S} = draw x (q*w) S)
    (u : ℝ) (hu : 0 < u) :
    μ.real {ω | Y ω ≤ u} ≤ massEvent x s (fun z => z ≤ u) ∧
    1 - μ.real {ω | Y ω ≤ u} ≤ massEvent x (s+q*u) (fun z => u < z) := by
  exact Entrance.queueBounds I x Ω μ a Y s q hx hs hq hm here hclock u hu

theorem trialIdentity (I : Type) [Fintype I] (x : I → ℝ) (r θ : ℝ) :
    (∑ S : Finset I, draw x r S * Real.exp (θ * ∑ i ∈ S, x i)) = trial x r θ := by
  exact Entrance.trialIdentity I x r θ

theorem truncationBound (I : Type) [Fintype I] (x : I → ℝ) (s M C v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : 0 ≤ M) (hM : ∀ i, x i ≤ M) (hs : 0 < s) (hv : 1 ≤ v)
    (h : Real.exp (-(C*v)) ≤ massEvent x s (fun z => z ≤ 1/v)) :
    s * truncation x v ≤ 2 * (1+s*M) * ((C+1)*v) := by
  exact Entrance.truncationBound I x s M C v hx hm hM hs hv h

theorem splitMoment (I : Type) [Fintype I] (x : I → ℝ) (r θ v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hv : 0 < v) :
    trial x r θ ≤ Real.exp ((θ + r*θ*Real.exp (θ/v^2)/v^2) * truncation x v) := by
  exact Entrance.splitMoment I x r θ v hx hr hθ hv

theorem escapeTime (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C K : ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hC : 0 < C) (hK : 0 < K)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hsmall : ∀ v : ℝ, 1 ≤ v → Real.exp (-(C*v)) ≤ f (1/v))
    (hlarge : ∀ᶠ u : ℝ in atTop, Real.exp (-(K*u^3)) ≤ 1 - f u) :
    Tendsto q atTop atTop := by
  exact Entrance.escapeTime I x s q F f C K hx hs hq hC hK hF hlim hsmall hlarge

theorem levelScale (I : Type) [Fintype I] (y : I → ℝ) (q s p C L : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A D : Ω → ℝ → ℝ) (e : Ω → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < s) (hp : 0 < p) (hL : 0 < L) (hS : 0 < size y)
    (hD : ∀ ω u, 0 < u → IsLUB ((fun w => -A ω w) '' Set.Icc 0 u) (D ω u))
    (herr : ∀ ω u, u ∈ Set.Icc (1/2 : ℝ) 2 → |A ω u - drift y q u| ≤ e ω)
    (hi : Integrable (fun ω => e ω ^ 2) μ)
    (he : (∫ ω, e ω ^ 2 ∂μ) ≤ C * size y ∧ C < L^2*p)
    (h2 : p ≤ μ.real {ω | D ω 2 < s})
    (h1 : p ≤ μ.real {ω | s ≤ D ω 1 ∧ D ω (1/2) < s}) :
    |drift y q 1| + size y ≤ 10*s + (22*L)^2 := by
  exact Entrance.levelScale I y q s p C L Ω μ A D e hy hs hp hL hS hD herr hi he h2 h1

theorem jumpTransform (I : Type) [Fintype I] (c : I → ℝ) (u θ : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u) (hθ : 0 ≤ θ) :
    Real.exp (θ*u * ∑ i, (c i)^2) * trial c u (-θ) ≤
      Real.exp (u * (∑ i, penalty (c i) θ) + u^2*θ/2 * ∑ i, (c i)^3) := by
  exact Entrance.jumpTransform I c u θ hc hu hθ

theorem subquadratic (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3)) :
    Tendsto (fun θ : ℝ => jumpRate c θ / θ^2) atTop (𝓝 0) := by
  exact Entrance.subquadratic c hc h3

theorem varianceRate (s τ κ K L : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (hs : 0 < s) (hk : 0 ≤ κ) (hL : 0 < L) (hc : ∀ i, 0 ≤ c i)
    (h3 : Summable (fun i => c i ^ 3)) (hn : normalizes p (s^2) L)
    (hu : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      p u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*K/2))
    (hl : 0 < κ → ∀ ε : ℝ, 0 < ε → ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧
      normalizes g ((s+ε)^2/κ) l ∧ ∀ᶠ u in 𝓝[>] 0, g u ≤ p u) :
    κ = 1 := by
  exact Entrance.varianceRate s τ κ K L p c hs hk hL hc h3 hn hu hl

theorem clippedJensen (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (G : ℝ → ℝ) (s h K u : ℝ) (hs : 0 < s) (hh : s/2 ≤ h)
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω => Z ω ^ 2) μ)
    (he : (∫ ω, Z ω ∂μ) ≤ 0) (h2 : (∫ ω, Z ω ^ 2 ∂μ) ≤ K*u)
    (ha : Antitone G) (hc : Continuous G) (hv : ConvexOn ℝ (Set.Ici 0) G)
    (hb : ∀ z, G z ∈ Set.Icc (0:ℝ) 1) :
    G (h + 2*K/s*u) ≤ ∫ ω, G (h + Z ω) ∂μ := by
  exact Entrance.clippedJensen Ω μ Z G s h K u hs hh hZ hZ2 he h2 ha hc hv hb

theorem shortBudget (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → ℝ → Ω → ℝ) (G : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (s t τ K d : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hg : ∀ u : ℝ, 0 < u → Antitone (G u) ∧ Continuous (G u) ∧
      ConvexOn ℝ (Set.Ici 0) (G u) ∧ ∀ z, G u z ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ v, normalizes (fun u => G u (s+v*u-u^2/2)) (s^2) (d*Real.exp (-(s*v))))
    (hZ : ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Integrable (Z m u) μ ∧ Integrable (fun ω => Z m u ω ^ 2) μ ∧
      (∫ ω, Z m u ω ∂μ) ≤ 0 ∧ (∫ ω, Z m u ω ^ 2 ∂μ) ≤ K*u ∧
      Real.exp (-(u * ∑ i ∈ range m, c i)) *
        (∫ ω, G u (s + (τ-squareSum c m)*u - u^2/2 + Z m u ω) ∂μ) ≤ p u) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ + 2*K/s - t + Real.log 2 / s := by
  exact Entrance.shortBudget Ω μ Z G p c s t τ K d hs hd hn hg ht hZ

theorem driftAtLevel (c : ℕ → ℝ) (s t τ C d : ℝ) (p R : ℝ → ℝ)
    (H W : ℝ → ℝ → ℝ) (hs : 0 < s) (hd : 0 < d)
    (hC : IsLUB (Set.range (squareSum c)) C)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hr : normalizes R (s^2) (2*d*Real.exp (-(s*(τ-C)))))
    (hh : ∀ ε : ℝ, 0 < ε → normalizes (H ε) (s^2) (2*d*Real.exp (-(s*(τ-C+ε)))))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤ W ε u ∧ W ε u ≤ 1)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in 𝓝[>] 0, W ε u * H ε u ≤ p u)
    (hhi : ∀ᶠ u : ℝ in 𝓝[>] 0, p u ≤ R u) :
    τ - C = t := by
  exact Entrance.driftAtLevel c s t τ C d p R H W hs hd hC hn hr hh hw hlo hhi

theorem identifyAtLevel (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C s : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (ha : τ - C = t)
    (hb : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : 0 < c 0 → 0 < μ.real (lateCrossing B M T s (c 0))) (hN : Measurable N)
    (hhit : μ.real {ω | s ≤ M ω} ≤ μ.real {ω | s ≤ N ω}) :
    τ = t ∧ ∀ i, c i = 0 := by
  exact Entrance.identifyAtLevel Ω μ B R M N T c τ t C s hc hm hcS ha hb hr hn hp hN hhit

theorem normalTailShape (u : ℝ) (hu : 0 < u) :
    Antitone (fun z => normalTail (z / Real.sqrt u)) ∧
    Continuous (fun z => normalTail (z / Real.sqrt u)) ∧
    ConvexOn ℝ (Set.Ici 0) (fun z => normalTail (z / Real.sqrt u)) ∧
    ∀ z, normalTail (z / Real.sqrt u) ∈ Set.Icc (0:ℝ) 1 := by
  exact Entrance.normalTailShape u hu

theorem millsLimit :
    Tendsto (fun x => x * normalTail x * Real.exp (x^2/2)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by
  exact Entrance.millsLimit

theorem normalShift (s v b : ℝ) (hs : 0 < s) :
    normalizes (fun u => normalTail ((s+v*u+b*u^2)/Real.sqrt u)) (s^2)
      ((Real.sqrt (2 * Real.pi))⁻¹ / s * Real.exp (-(s*v))) := by
  exact Entrance.normalShift s v b hs

theorem reflectionLimit (s a δ : ℝ) (F : ℝ → ℝ) (hs : 0 < s)
    (hF : ∀ᶠ u : ℝ in 𝓝[>] 0,
      reflected a (s+δ*u) u ≤ F u ∧ F u ≤ reflected a (s+δ*u-u^2/2) u) :
    normalizes F (s^2) (2*((Real.sqrt (2 * Real.pi))⁻¹ / s) * Real.exp (-(s*(a+δ)))) := by
  exact Entrance.reflectionLimit s a δ F hs hF

theorem gaussianLower (s ε τ κ : ℝ) (η p : ℝ → ℝ) (hs : 0 < s)
    (hε : 0 < ε) (hk : 0 < κ) (hη : Tendsto η (𝓝[>] 0) (𝓝 1))
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0, η u *
      normalTail ((s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u)) ≤ p u) :
    ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧ normalizes g ((s+ε)^2/κ) l ∧
      ∀ᶠ u in 𝓝[>] 0, g u ≤ p u := by
  exact Entrance.gaussianLower s ε τ κ η p hs hε hk hη h

theorem terminalTest (s t : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      Real.exp (-(C*v)) ≤ normalTail ((s+t*(1/v)-(1/v)^2/2) / Real.sqrt (1/v)) := by
  exact Entrance.terminalTest s t hs

theorem survivalTestBound (s t : ℝ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u →
      Real.exp (-(K*u^3)) ≤ survivalTest s t u := by
  exact Entrance.survivalTestBound s t hs

theorem escapeFromObservation (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s t : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hterminal : ∀ u ∈ Set.Ioc (0:ℝ) 1,
      normalTail ((s+t*u-u^2/2) / Real.sqrt u) ≤ f u)
    (hstrip : ∀ᶠ u : ℝ in atTop, survivalTest s t u ≤ 1 - f u) :
    Tendsto q atTop atTop := by
  exact Entrance.escapeFromObservation I x s t q F f hx hs hq hF hlim hterminal hstrip

theorem queueCrossing (n : ℕ) (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) (htie : avoidsEnds x q s a) :
    IsLeast {w : ℝ | 0 ≤ w ∧ exploration x q a w ≤ -s} (stopTime x q s a) ∧
      ∀ u : ℝ, 0 < u → (s ≤ crossing x q a u ↔ stopTime x q s a ≤ u) := by
  exact Entrance.queueCrossing n x q s a hx hq hs htie

theorem shiftedCDF (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hs : 0 < s) (hq : ∀ n, 0 < q n) (hdiv : Tendsto q atTop atTop)
    (hmono : ∀ n, Monotone (F n)) (hc : ∀ u : ℝ, 0 < u → ContinuousAt p u)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u)) := by
  exact Entrance.shiftedCDF s q F p hs hq hdiv hmono hc hobs

theorem compactBounds (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
      (∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u))) ∧
      ScaleBounded N x q := by
  exact Entrance.compactBounds N x q s t K F p hN hx hq hs hclock hp hobs

theorem extractWeights (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hb : ScaleBounded N x q)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ψ ∧ Profile N x q (φ ∘ ψ) τ b c := by
  exact Entrance.extractWeights N x q hx hq hb φ hφ

theorem prefixUpper (s τ κ : ℝ) (c : ℕ → ℝ) (hi : ℝ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3))
    (h : PrefixFacts s τ κ c hi) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      hi u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*jumpCubic c/2) := by
  exact Entrance.prefixUpper s τ κ c hi hc h3 h

theorem identifyProfile (s t τ b : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ) (lo hi : ℝ → ℝ)
    (hs : 0 < s) (hp : BrownianFacts s t p)
    (hc : ∀ i, 0 ≤ c i) (ha : Antitone c) (h3 : Summable (fun i => c i ^ 3))
    (hb : jumpCubic c ≤ b) (h : PathFacts s t (p 1) τ (b-jumpCubic c) c lo hi)
    (hsand : ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u) :
    τ = t ∧ b = 1 ∧ ∀ i, c i = 0 := by
  exact Entrance.identifyProfile s t τ b p c lo hi hs hp hc ha h3 hb h hsand

theorem arrayConverse (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hpath : LimitFacts N x q s t (p 1) F)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
    Tendsto (fun n => moment 3 (x n) / (moment 2 (x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => q n - 1 / moment 2 (x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (x n) / moment 2 (x n)) atTop (𝓝 0) := by
  exact Entrance.arrayConverse N x q s t K F p hN hx hq hs hclock hp hpath hobs

theorem markedSubsetLaw (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) (S : Finset (Fin n)) :
    markedLaw x s ν (fun z => reached z.1 z.2 = S) =
      μ.real {ω | marked (a ω) (stopTime x q s (a ω)) = S} := by
  exact Entrance.markedSubsetLaw n x q s ν Ω μ a hx hq hs hν ha htie S

theorem graphQueue (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) :
    ∀ u, μ.real {ω | stopTime x q s (a ω) - s/q ≤ u} = graphCDF x s ν u := by
  exact Entrance.graphQueue n x q s ν Ω μ a hx hq hs hν ha htie

theorem markContinuity (s L : ℝ) (f : ℝ → ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) :
    (∀ z : MassSpace, Tendsto (fun m => finiteMark s f (fun i => |z i|) (range m))
      atTop (𝓝 (markKernel s f z))) ∧
    (∀ z w : MassSpace, |markKernel s f z - markKernel s f w| ≤
      s * L * ‖z-w‖ * (‖z‖ + ‖w‖)) ∧ Continuous (markKernel s f) := by
  exact Entrance.markContinuity s L f hs hL hf

theorem markComponents (n : ℕ) (x : Fin n → ℝ) (s : ℝ) (G : SimpleGraph (Fin n))
    (f : ℝ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ M, draw x s M * f (∑ i ∈ reached G M, x i)) = markKernel s f (masses x G) := by
  exact Entrance.markComponents n x s G f hx

theorem massTransfer (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hp : ∀ u, 0 < u → ContinuousAt p u)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by
  exact Entrance.massTransfer A B μ s p hs hA hB hp href

theorem graphConverse (A : GraphArray) (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.graphConverse A s t K p hs hclock hp hpath hobs

theorem massConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.massConverse A B μ s t K p hs hclock hp hpath hA hB href

theorem signMaximum (n : ℕ) (w rank : Fin n → ℝ)
    (U : (Fin n → Bool) → Finset (Fin n))
    (hU : ∀ σ, ∀ i ∈ U σ, ∀ j, rank j ≤ rank i → j ∈ U σ) :
    (∑ σ : Fin n → Bool, (∑ i ∈ U σ, if σ i then w i else -w i)^2) ≤
      8 * (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, (w i)^2 := by
  exact Entrance.signMaximum n w rank U hU

theorem clockEstimate (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s) : ClockEstimate x q s 128 := by
  exact Entrance.clockEstimate n x q s hx hq hs

theorem graphNecessity (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.graphNecessity A s t p hs hp hpath hobs

theorem massNecessity (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.massNecessity A B μ s t p hs hp hpath hA hB href

theorem weakCrossing (M : ℕ → Measure ℝ) (L : Measure ℝ) (s : ℝ)
    (hM : ∀ n, IsProbabilityMeasure (M n)) (hL : IsProbabilityMeasure L) (hw : WeakReal M L) :
    (∀ v < L.real (Set.Ioi s), ∀ᶠ n in atTop, v ≤ (M n).real (Set.Ioi s)) ∧
    (∀ v > L.real (Set.Ici s), ∀ᶠ n in atTop, (M n).real (Set.Ici s) ≤ v) := by
  exact Entrance.weakCrossing M L s hM hL hw

theorem supremumCDF (A : GraphArray) (n : ℕ) (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    IsProbabilityMeasure (A.supremumLaw n u) ∧
      (A.supremumLaw n u).real (Set.Ici s) = A.observation s n (u-s/A.q n) := by
  exact Entrance.supremumCDF A n s u hs hu

theorem referenceObservation (A : GraphArray) (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hc : ∀ u, 0 < u → ContinuousAt p u) (hr : ReferenceSuprema A s p) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by
  exact Entrance.referenceObservation A s p hs hc hr

theorem processComparisons (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B J : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (s t p₁ τ κ : ℝ)
    (c : ℕ → ℝ) (hs : 0 < s) (hc : ∀ i, 0 ≤ c i)
    (h : ProcessFacts μ B J T s t p₁ τ κ c) :
    PathFacts s t p₁ τ κ c (fun u => μ.real {ω | s < peak (height B J τ κ) u ω})
      (fun u => μ.real {ω | s ≤ peak (height B J τ κ) u ω}) := by
  exact Entrance.processComparisons Ω μ B J T s t p₁ τ κ c hs hc h

theorem profilePassage (A : GraphArray) (s t p₁ : ℝ) (hs : 0 < s)
    (h : ProfileLimits A s t p₁) :
    LimitFacts A.N A.x A.q s t p₁ (A.observation s) := by
  exact Entrance.profilePassage A s t p₁ hs h

theorem singleMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : ProfileLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.singleMarkConverse A s t p hs hp h hobs

theorem componentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : ProfileLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.componentConverse A B μ s t p hs hp h hA hB hr

theorem prefixMaximum (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (s τ κ u : ℝ) (hk : 0 ≤ κ) (hu : 0 < u)
    (m : ℕ) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) :
    μ.real {ω | s-δ < peak (height B (jumpPrefix c T m) τ κ) u ω} ≤
      prefixTest s τ κ c u θ δ m := by
  exact Entrance.prefixMaximum Ω μ B T c h hc s τ κ u hk hu m θ δ hθ hδ

theorem driverPaths (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hsum : Summable (fun i => c i ^ 3))
    (s t p₁ τ κ : ℝ) (hk : 0 ≤ κ) (hw : WienerCrossings μ B s t p₁) :
    ∃ T' : Ω → ℕ → ℝ, T' =ᵐ[μ] T ∧ ProcessFacts μ B (jumpSum c T') T' s t p₁ τ κ c := by
  exact Entrance.driverPaths Ω μ B T c h hc hsum s t p₁ τ κ hk hw

theorem driverMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : DriverLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.driverMarkConverse A s t p hs hp h hobs

theorem driverComponentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : DriverLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact Entrance.driverComponentConverse A B μ s t p hs hp h hA hB hr

theorem profileSupremum (A : GraphArray) (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ)
    (hp : Profile A.N A.x A.q ρ τ b c) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (h : DriverLaw μ B T c)
    (u : ℝ) (hu : 0 < u) :
    WeakReal (fun k => A.supremumLaw (ρ k) u)
      (μ.map (peak (height B (jumpSum c T) τ (b-jumpCubic c)) u)) := by
  exact Entrance.profileSupremum A ρ τ b c hp Ω μ B T h u hu

theorem universalProfiles (A : GraphArray) (s t p₁ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (hw : WienerCrossings μ B s t p₁) : DriverLimits A s t p₁ := by
  exact Entrance.universalProfiles A s t p₁ Ω μ B hm hc hb hw

theorem scaledProfile (A : GraphArray) (t : ℝ) (ha : Scaling A t) :
    Tendsto A.q atTop atTop ∧ Profile A.N A.x A.q id t 1 (fun _ => 0) := by
  exact Entrance.scaledProfile A t ha

theorem uniformExample (t : ℝ) : ∃ A : GraphArray, Scaling A t ∧
    ∀ n, A.N n = (n+1)^3 ∧ ∀ i, A.x n i = 1 / ((n:ℝ)+1)^2 := by
  exact Entrance.uniformExample t

theorem wienerLaw (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) (s t : ℝ) (hs : 0 < s) :
    let p := fun u => μ.real {ω | s ≤ peak (basePath B t) u ω}
    BrownianFacts s t p ∧ WienerCrossings μ B s t (p 1) ∧
    ∀ u : ℝ, 0 < u → μ.real {ω | s < peak (basePath B t) u ω} = p u := by
  exact Entrance.wienerLaw Ω μ B hm hc hb s t hs

theorem markedCriterion (A : GraphArray) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s) :
    (∀ u : ℝ, 0 < u → Tendsto (fun n => A.observation s n u) atTop
      (𝓝 (μ.real {ω | s ≤ peak (basePath B t) u ω}))) ↔ Scaling A t := by
  exact Entrance.markedCriterion A Ω μ B hm hc hb s t hs

theorem commonLimit (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (ha : MassLimit A ν) (hg : MassLimit G ν)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) :
    Scaling A t := by
  exact Entrance.commonLimit A G t ν hG ha hg Ω μ B hm hc hb

theorem existsWiener :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : Ω → ℝ → ℝ), Measurable B ∧ (∀ ω, Continuous (B ω)) ∧
      ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ := by
  exact Entrance.Wiener.existsWiener

theorem entranceCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ) :
    letI := borel MassSpace
    ∃ Z : Ω → MassSpace, Measurable Z ∧
      (∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) ∧
      ∀ A : GraphArray, MassLimit A (μ.map Z) ↔ Scaling A t := by
  exact Entrance.entranceCriterion Ω μ B hm hc hb t

theorem rankedCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) (A : GraphArray) :
    letI := borel MassSpace
    MassLimit A (μ.map Z) ↔ Scaling A t := by
  exact Entrance.rankedCriterion Ω μ B hm hc hb t Z hZ he A

theorem sharedCriterion (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (hg : MassLimit G ν) :
    MassLimit A ν ↔ Scaling A t := by
  exact Entrance.sharedCriterion A G t ν hG hg

theorem markedExcursions (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω))
    (L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L) (hB : ∃ C : ℝ, ∀ u, |f u| ≤ C)
    (hf : ∀ u v, |f u - f v| ≤ L * |u-v|) :
    (∫ ω, markKernel s f (Z ω) ∂μ) = ∫ ω, f (Forward.passage (basePath B t ω) s) ∂μ := by
  exact Entrance.markedExcursions Ω μ B hm hc hb s t hs Z hZ he L f hL hB hf

end EntranceChallenge
