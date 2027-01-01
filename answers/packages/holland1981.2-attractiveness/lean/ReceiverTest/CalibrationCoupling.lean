module

public import ReceiverTest.CalibrationScales
public import ReceiverTest.Wilks

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {x : Odds} {b : ℕ → ℝ} {k : ℕ → ℕ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma compare_sum (hc : comparable x b) (hl : coupled x b P) (hk : Tendsto k atTop atTop)
    (he : negligible (fun i => P (k i)) (fun _ => 1)
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    negligible (fun i => P (k i)) s
      (fun i ω => receiverGain ω.1 - poissonSum (degree x (k i)) ω.2) := by
  have h₁ := scale_error (a := s) one_pos he
    ((hs.eventually_ge_atTop 1).mono fun _ hi => by simpa)
  have h₂ := deterministic_vanish (P := fun i => P (k i)) (u := fun _ => 1)
    (hs.const_div_atTop 1) (hs.eventually_gt_atTop 0)
  have h₃ := total_control hc hl hk hs
  have ht : negligible (fun i => P (k i)) s
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2) := by
    refine h₁.combine h₂ fun i ω => ?_
    exact (by simpa using abs_add_le (receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1) 1)
  refine ht.combine h₃ fun i ω => ?_
  convert abs_sub (receiverGain ω.1 - poissonGain (degree x (k i)) ω.2)
    (D (k i*degree x (k i)) (∑ j, (ω.2 j:ℝ))) using 2
  unfold poissonGain
  ring

lemma known_low (hc : comparable x b) (hl : coupled x b P)
    (hk : Tendsto k atTop atTop) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (he : negligible (fun i => P (k i)) (fun _ => 1)
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1)) :
    Tendsto (fun i => kolmogorov
      (fun t => (P (k i)).real {ω | knownZ (degree x (k i)) ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) := by
  let s := fun i => knownScale x (k i)
  have hs : ∀ i, 0 ≤ s i := fun i => by unfold s knownScale; positivity
  have hp : ∀ᶠ i in atTop, 0 < s i :=
    (hk.eventually_gt_atTop 0).mono fun _ hi => known_pos hc _ hi
  have hu : gauss (fun i => P (k i)) s
      (fun i ω => poissonSum (degree x (k i)) ω.2 - k i * phi (degree x (k i))) := by
    have h₀ := (hk.eventually_gt_atTop 0).mono fun _ hi => degree_pos hc hi
    apply (poissonKnownNormal k _ hk h₀ hd ht).congr
    intro i
    congr 1
    funext t
    exact ((coupled_counts hl (k i)).measureReal_eq
      (p := fun y => poissonSum (degree x (k i)) y - k i * phi (degree x (k i)) ≤ s i*t)
      MeasurableSet.of_discrete).symm
  have hf : gauss (fun i => P (k i)) s
      (fun i ω => receiverGain ω.1 - k i * phi (degree x (k i))) := by
    apply hu.transfer hs
    simp only [sub_sub_sub_cancel_right]
    exact compare_sum hc hl hk he (known_growth hc hk hd ht)
  apply hf.change_scale (a := s) hs hp
  exact tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi.ne').symm)

lemma plugin_finite (hc : comparable x b) (hl : coupled x b P)
    (hs : couplingEstimate x P)
    (hk : Tendsto k atTop atTop) {a : ℝ} (ha : 0 ≤ a)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 a))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hu : Tendsto (fun i => k i * degree x (k i)^2) atTop atTop)
    (he : a = 0 → negligible (fun i => P (k i)) (fun _ => 1)
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1))
    (h₁ : negligible (fun i => P (k i)) (fun i => pluginScale x (k i))
      (fun i ω => k i*(phi (sampleDegree ω.1) - phi (degree x (k i))) -
        deriv phi (degree x (k i)) * ((∑ j, (ω.2 j : ℝ)) - k i * degree x (k i))))
    (h₂ : negligible (fun i => P (k i)) (fun i => pluginScale x (k i))
      (fun i ω => empiricalScale ω.1 - pluginScale x (k i))) :
    Tendsto (fun i => kolmogorov
      (fun t => (P (k i)).real {ω | pluginZ ω.1 ≤ t}) normalCDF) atTop (𝓝 0) := by
  let s := fun i => pluginScale x (k i)
  have h₀ := (hk.eventually_gt_atTop 0).mono fun _ hi => degree_pos hc hi
  have hs₀ : ∀ i, 0 ≤ s i := fun i => by unfold s pluginScale; positivity
  have hp : ∀ᶠ i in atTop, 0 < s i :=
    (hk.eventually_gt_atTop 0).mono fun _ hi => plugin_pos hc _ hi
  have hf : gauss (fun i => P (k i)) s
      (fun i ω => poissonResidual (degree x (k i)) ω.2) := by
    apply (poissonProjectedNormal k _ hk h₀ a ha hd hu).congr
    intro i
    congr 1
    funext t
    exact ((coupled_counts hl (k i)).measureReal_eq
      (p := fun y => poissonResidual (degree x (k i)) y ≤ s i*t)
      MeasurableSet.of_discrete).symm
  have hn : negligible (fun i => P (k i)) s
      (fun i ω => receiverGain ω.1 - poissonSum (degree x (k i)) ω.2) := by
    rcases ha.eq_or_lt with rfl|ha'
    · exact compare_sum hc hl hk (he rfl) (plugin_growth hc hk hd hu)
    obtain ⟨B,hB,hb⟩ := positive_scale ha' hd
    have ht' : Tendsto (fun i => Real.log (k i)^10) atTop atTop :=
      (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
    have ht₀ : ∀ᶠ i in atTop, degree x (k i) < Real.log (k i)^10 := by
      filter_upwards [ht'.eventually_gt_atTop (a+1),
        hd.eventually_lt_const (by linarith : a < a+1)] with i hi hj
      exact hj.trans hi
    exact scale_error (a := s) (s := fun i => Real.sqrt (k i)) hB (sparse_reduction hc hl hs hk ht₀ ht) hb
  have hz : gauss (fun i => P (k i)) s (fun _ ω => pluginDiff ω.1) := by
    refine hf.transfer hs₀ (hn.combine h₁ ?_)
    intro i ω
    convert abs_sub (receiverGain ω.1 - poissonSum (degree x (k i)) ω.2)
      (k i*(phi (sampleDegree ω.1) - phi (degree x (k i))) -
        deriv phi (degree x (k i))*((∑ j, (ω.2 j:ℝ)) - k i*degree x (k i))) using 2
    unfold poissonResidual pluginDiff
    ring
  have hc' := gauss.divide (Ω := fun i => Row (k i)) (P := fun i => P (k i)) (s := s)
    (X := fun i ω => pluginDiff ω.1) (Y := fun i ω => empiricalScale ω.1)
    (Z := fun i ω => pluginZ ω.1) hz hs₀ hp h₂ (fun i ω hv => plugin_ratio ω.1 hv)
  exact hc'

end Fitting
end ReceiverTest
