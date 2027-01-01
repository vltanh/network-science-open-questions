module

public import ReceiverTest.CalibrationCoupling
public import ReceiverTest.PluginLarge
public import ReceiverTest.PluginResidual

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {x : Odds} {b : ℕ → ℝ} {k : ℕ → ℕ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma plugin_infinite (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hk : Tendsto k atTop atTop) (hd : Tendsto (fun i => degree x (k i)) atTop atTop) :
    Tendsto (fun i => kolmogorov
      (fun t => (P (k i)).real {ω | pluginZ ω.1 ≤ t}) normalCDF) atTop (𝓝 0) := by
  have hh := calibrated_positive hc hl hq hs hk ⟨1,one_pos,hd.eventually_ge_atTop 1⟩
    2 (by norm_num) (variance_large.comp hd)
  let s := fun i => Real.sqrt (k i) * Real.sqrt 2
  have hs' : ∀ i, 0 ≤ s i := fun i => by unfold s; positivity
  have hp : ∀ᶠ i in atTop, 0 < s i := by
    filter_upwards [hk.eventually_gt_atTop 0] with i hi
    unfold s; positivity
  have he : ∀ᶠ i in atTop, Real.sqrt (k i) ≤ 1*s i := by
    apply Eventually.of_forall
    intro i
    rw [one_mul]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by norm_num)
  obtain ⟨h₁,h₂⟩ := pluginLarge x b P hc hl k hk hd
  have h₃ := scale_error (a := s) one_pos h₂ he
  have hu : gauss (fun i => P (k i)) s (fun _ ω => pluginDiff ω.1) := by
    apply hh.transfer hs'
    apply abs_error (scale_error one_pos h₁ he)
    intro i ω
    rw [pluginDiff,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_mul,abs_sub_comm]
  exact gauss.divide (Ω := fun i => Row (k i)) (P := fun i => P (k i)) (s := s)
    (X := fun _ ω => pluginDiff ω.1) (Y := fun _ ω => empiricalScale ω.1)
    (Z := fun _ ω => pluginZ ω.1) hu hs' hp h₃ (fun _ ω hv => plugin_ratio ω.1 hv)

lemma known_limit (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (he : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → Tendsto (fun i => degree x (k i)) atTop (𝓝 0) →
      negligible (fun i => P (k i)) (fun _ => 1)
        (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1))
    (ht : Tendsto (fun n => n*degree x n) atTop atTop) :
    Tendsto (fun n => kolmogorov
      (fun t => (P n).real {ω | knownZ (degree x n) ω.1 ≤ t}) normalCDF) atTop (𝓝 0) := by
  apply split_degree hc
  · intro k hk hd
    exact known_positive hc hl hq hs hk ⟨1,one_pos,hd.eventually_ge_atTop 1⟩
      2 (by norm_num) (variance_large.comp hd)
  intro k hk a ha hd
  rcases ha.eq_or_lt with rfl|ha
  · exact known_low hc hl hk hd (ht.comp hk) (he k hk hd)
  have hu := (variance_continuous.continuousAt (Ioi_mem_nhds ha)).tendsto.comp hd
  have h₀ := hd.eventually_const_lt (half_lt_self ha)
  exact known_positive hc hl hq hs hk ⟨a/2,by positivity,h₀.mono fun _ h => h.le⟩
    _ (variance_pos _ ha) hu

lemma plugin_limit {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    [∀ n, IsProbabilityMeasure (aggregate R n)] (hc : comparable x b) (hr : cellBounds x b R)
    (hq : scoreEstimates x b (aggregate R)) (hs : couplingEstimate x (aggregate R))
    (he : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → Tendsto (fun i => degree x (k i)) atTop (𝓝 0) →
      negligible (fun i => aggregate R (k i)) (fun _ => 1)
        (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1))
    (ht : Tendsto (fun n => n*degree x n^2) atTop atTop) :
    Tendsto (fun n => kolmogorov
      (fun t => (aggregate R n).real {ω | pluginZ ω.1 ≤ t}) normalCDF) atTop (𝓝 0) := by
  apply split_degree hc
  · intro k hk hd
    exact plugin_infinite hc hr.1 hq hs hk hd
  intro k hk a ha hd
  obtain ⟨h₁,h₂⟩ := pluginResidual x b R hc hr k hk a ha hd (ht.comp hk)
  refine plugin_finite hc hr.1 hs hk ha hd ((mean_grows hc ht).comp hk) (ht.comp hk)
    ?_ h₁ h₂
  rintro rfl
  exact he k hk hd

open Matching

lemma law_cdf {n : ℕ} {P Q : Measure (Row n)} (h : P.map observed = Q.map observed)
    (F : ℝ → ℝ → ℝ) :
    (fun t => P.real {ω | F (receiverGain ω.1) (arcCount ω.1) ≤ t}) =
      (fun t => Q.real {ω | F (receiverGain ω.1) (arcCount ω.1) ≤ t}) := by
  funext t
  have hs (μ : Measure (Row n)) : μ.real {ω | F (receiverGain ω.1) (arcCount ω.1) ≤ t} =
      (μ.map observed).real {A | F (receiverGain A) (arcCount A) ≤ t} := by
    rw [map_real]
    congr 1
    ext
    simp [observed_gain,arcCount,observed_arc]
  rw [hs,h,← hs]

lemma law_known {n : ℕ} {P Q : Measure (Row n)} (h : P.map observed = Q.map observed)
    (d : ℝ) :
    (fun t => P.real {ω | knownZ d ω.1 ≤ t}) = (fun t => Q.real {ω | knownZ d ω.1 ≤ t}) :=
  law_cdf h fun v _ => (v - n * phi d)/(Real.sqrt n * Real.sqrt (devianceVariance d))

lemma law_plugin {n : ℕ} {P Q : Measure (Row n)} (h : P.map observed = Q.map observed) :
    (fun t => P.real {ω | pluginZ ω.1 ≤ t}) = (fun t => Q.real {ω | pluginZ ω.1 ≤ t}) :=
  law_cdf h fun v m => if m = 0 then 0 else
    (v - n * phi (m/n))/(Real.sqrt n * Real.sqrt (projectedVariance (m/n)))

end Fitting
end ReceiverTest
