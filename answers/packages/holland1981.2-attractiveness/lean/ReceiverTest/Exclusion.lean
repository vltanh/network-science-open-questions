module

public import ReceiverTest.NormalAgreement

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ}

private lemma zero_excluded (hc : comparable x b) (hl : coupled x b P)
    (hs : couplingEstimate x P) (hgap : Tendsto (referenceGap P) atTop (𝓝 0))
    (hk : Tendsto k atTop atTop) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    False := by
  have hv := vanishingDegree x b P hc hl hs k hk hd 1 one_pos
  have hh := (standard_from_gap hgap).comp hk
  have h : ∀ i, 1 - receiverCDF (P (k i)) (k i) ≤
      (P (k i)).real {ω | 1*k i < |receiverGain ω.1|} := by
    intro i
    rw [receiverCDF,← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    refine measureReal_mono ?_
    intro ω hω
    change ¬receiverGain ω.1 ≤ k i at hω
    rw [Set.mem_ofPred_eq,one_mul]
    exact (lt_of_not_ge hω).trans_le (le_abs_self _)
  have hv' : (1:ℝ)-1/2 ≤ 0 :=
    le_of_tendsto_of_tendsto (hh.const_sub 1) hv (Eventually.of_forall h)
  norm_num at hv'

private lemma finite_excluded (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hgap : Tendsto (referenceGap P) atTop (𝓝 0))
    (hk : Tendsto k atTop atTop) {d : ℝ} (hp : 0 < d)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 d)) : False := by
  have hvar := (varianceLimits.2.1.continuousAt (Ioi_mem_nhds hp)).tendsto.comp hd
  have hv := varianceLimits.1 d hp
  have hlow : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i) :=
    ⟨d/2,by positivity,(hd.eventually_const_lt (by linarith : d/2 < d)).mono fun _ hi => hi.le⟩
  have hf := receiverNormal x b P hc hl hq hs k hk hlow _ hv hvar
  obtain ⟨hz,he⟩ := normal_agreement (x := x) hk hv hf hgap
  have hφ : Tendsto (fun i => phi (degree x (k i))-1) atTop (𝓝 0) := by
    refine (hz.div_atTop (sqrt_growth.comp hk)).congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with i hi
    change displacement x (k i)/Real.sqrt (k i) = _
    rw [displacement,mul_div_cancel_left₀ _ (by positivity : Real.sqrt (k i) ≠ 0)]
  have he' : phi d = 1 := sub_eq_zero.mp (tendsto_nhds_unique
    (((phi_deriv d hp).continuousAt.tendsto.comp hd).sub_const 1) hφ)
  obtain ⟨d₀,h₁,h₂,_,_,hu,_,_⟩ := poissonUnique
  have hroot := (hu d hp).mp he'
  subst d₀
  obtain ⟨_,_,h₃,h₄⟩ := poissonMismatch d h₁.le h₂.le
  exact (h₃.trans_lt h₄).ne he

lemma growing_if_calibrated (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hgap : Tendsto (referenceGap P) atTop (𝓝 0)) : Tendsto (degree x) atTop atTop := by
  by_contra h
  rw [tendsto_atTop] at h
  obtain ⟨B,hB⟩ := not_forall.mp h
  have hb : ∃ᶠ n in atTop, degree x n ∈ Set.Icc 0 B := by
    exact ((not_eventually.mp hB).and_eventually (eventually_gt_atTop 0)).mono fun _ h =>
      ⟨(degree_pos hc h.2).le,le_of_not_ge h.1⟩
  obtain ⟨d,hd,k,hk,hlim⟩ := isCompact_Icc.tendsto_subseq' hb
  rcases hd.1.eq_or_lt with rfl|hp
  · exact zero_excluded hc hl hs hgap hk.tendsto_atTop hlim
  · exact finite_excluded hc hl hq hs hgap hk.tendsto_atTop hp hlim

end ReceiverTest
