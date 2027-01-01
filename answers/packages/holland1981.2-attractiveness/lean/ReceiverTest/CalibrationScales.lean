module

public import ReceiverTest.NormalScale
public import ReceiverTest.ProjectedNormal
public import ReceiverTest.GraphThreshold

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {x : Odds} {b : ℕ → ℝ} {k : ℕ → ℕ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma finite_subseq {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hg : ¬ Tendsto d atTop atTop) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun i => d (k i)) atTop (𝓝 a) := by
  rw [tendsto_atTop] at hg
  obtain ⟨B,hB⟩ := not_forall.mp hg
  have hb : ∃ᶠ n in atTop, d n ∈ Set.Icc 0 B :=
    ((not_eventually.mp hB).and_eventually hd).mono fun _ h => ⟨h.2,le_of_not_ge h.1⟩
  obtain ⟨a,ha,k,hk,hu⟩ := isCompact_Icc.tendsto_subseq' hb
  exact ⟨a,ha.1,k,hk.tendsto_atTop,hu⟩

lemma split_degree {G : ℕ → ℝ} (hc : comparable x b)
    (large : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun i => degree x (k i)) atTop atTop → Tendsto (G ∘ k) atTop (𝓝 0))
    (bounded : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ a : ℝ, 0 ≤ a → Tendsto (fun i => degree x (k i)) atTop (𝓝 a) →
        Tendsto (G ∘ k) atTop (𝓝 0)) : Tendsto G atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  have hu := hk
  by_cases h : Tendsto (fun i => degree x (k i)) atTop atTop
  · exact ⟨id,large k hu h⟩
  rw [tendsto_atTop] at h
  obtain ⟨B,hB⟩ := not_forall.mp h
  have hb : ∃ᶠ i in atTop, degree x (k i) ∈ Set.Icc 0 B :=
    ((not_eventually.mp hB).and_eventually (hu.eventually_gt_atTop 0)).mono fun _ h =>
      ⟨(degree_pos hc h.2).le,le_of_not_ge h.1⟩
  obtain ⟨a,ha,m,hm,hl⟩ := isCompact_Icc.tendsto_subseq' hb
  exact ⟨m,bounded _ (hu.comp hm.tendsto_atTop) a ha.1 hl⟩

def knownScale (x : Odds) (n : ℕ) := Real.sqrt n * Real.sqrt (devianceVariance (degree x n))

def pluginScale (x : Odds) (n : ℕ) := Real.sqrt n * Real.sqrt (projectedVariance (degree x n))

def empiricalScale {n : ℕ} (A : Digraph n) :=
  Real.sqrt n * Real.sqrt (projectedVariance (sampleDegree A))

lemma plugin_ratio {n : ℕ} (A : Digraph n) (h : 0 < empiricalScale A) :
    pluginZ A = pluginDiff A / empiricalScale A := by
  have hn : arcCount A ≠ 0 := by
    intro he
    have h₀ : projectedVariance 0 = 0 := by
      have hφ : phi 0 = 0 := by
        rw [phi,tsum_eq_single 0 (fun j hj => by simp [prob,zero_pow hj])]
        simp [D]
      rw [projectedVariance,zero_mul,sub_zero,devianceVariance,hφ]
      rw [tsum_eq_single 0 (fun j hj => by simp [prob,zero_pow hj])]
      simp [D]
    simp [empiricalScale,sampleDegree,he,h₀] at h
  rw [pluginZ,ite_eq_right hn]
  rfl

lemma known_pos (hc : comparable x b) (n : ℕ) (hn : 0 < n) : 0 < knownScale x n :=
  mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (Real.sqrt_pos.mpr (variance_pos _ (degree_pos hc hn)))

lemma plugin_pos (hc : comparable x b) (n : ℕ) (hn : 0 < n) : 0 < pluginScale x n :=
  mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (Real.sqrt_pos.mpr (projectedMoments _ (degree_pos hc hn)).2.2.2)

lemma scale_growth {v : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hh : Tendsto (fun i => k i*v i) atTop atTop) :
    Tendsto (fun i => Real.sqrt (k i)*Real.sqrt (v i)) atTop atTop := by
  refine (Real.tendsto_sqrt_atTop.comp hh).congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with i hi
  exact Real.sqrt_mul (Nat.cast_nonneg _) _

lemma known_growth (hc : comparable x b) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun i => knownScale x (k i)) atTop atTop := by
  apply scale_growth (v := fun i => devianceVariance (degree x (k i))) hk
  have h₀ := tendsto_nhdsWithin_iff.mpr ⟨hd,(hk.eventually_gt_atTop 0).mono fun i hi =>
    Set.mem_Ioi.mpr (degree_pos hc hi)⟩
  have h₁ := (Projection.known_small.comp h₀).eventually_const_lt (by norm_num : (1:ℝ)<4)
  have h₂ := (Real.tendsto_log_nhdsGT_zero.comp h₀).eventually_le_atBot (-1)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [h₁,h₂,hk.eventually_gt_atTop 0] with i h1 h2 hi
  let d := degree x (k i)
  have hp : 0 < d := degree_pos hc hi
  have hz : Real.log d ≤ -1 := h2
  have hu : 1 ≤ Real.log d ^ 2 := by nlinarith
  have hv : 1 < devianceVariance d / (d*Real.log d^2) := h1
  have hh : 0 < d*Real.log d^2 := by positivity
  have ha := (one_lt_div hh).mp hv
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right hp.le hu).trans ha.le) (Nat.cast_nonneg _)

lemma plugin_growth (hc : comparable x b) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)^2) atTop atTop) :
    Tendsto (fun i => pluginScale x (k i)) atTop atTop := by
  apply scale_growth (v := fun i => projectedVariance (degree x (k i))) hk
  have h₀ := tendsto_nhdsWithin_iff.mpr ⟨hd,(hk.eventually_gt_atTop 0).mono fun i hi =>
    Set.mem_Ioi.mpr (degree_pos hc hi)⟩
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh := ht.atTop_mul_pos (by positivity) (Projection.projected_small.comp h₀)
  refine hh.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with i hi
  have hp := degree_pos hc hi
  dsimp [Function.comp_def]
  field_simp

lemma positive_scale
    {a : ℝ} (ha : 0 < a) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, Real.sqrt (k i) ≤ B*pluginScale x (k i) := by
  have hv := (projectedMoments a ha).2.2.2
  have hh := (projectedLimits.2.1.continuousAt (Ioi_mem_nhds ha)).tendsto.comp hd
  have hp := Real.sqrt_pos.mpr hv
  refine ⟨2/Real.sqrt (projectedVariance a),by positivity,?_⟩
  filter_upwards [hh.sqrt.eventually_const_lt (half_lt_self hp)] with i hi
  unfold pluginScale
  have ht : Real.sqrt (projectedVariance a) / 2 < Real.sqrt (projectedVariance (degree x (k i))) := hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg (k i))]

lemma calibrated_positive (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hk : Tendsto k atTop atTop)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    gauss (fun i => P (k i)) (fun i => Real.sqrt (k i)*Real.sqrt v)
      (fun i ω => receiverGain ω.1 - k i * phi (degree x (k i))) :=
  gauss.from_scaled (Ω := fun i => Row (k i)) (P := fun i => P (k i))
    (m := fun i => k i * phi (degree x (k i))) (s := fun i => Real.sqrt (k i)) (X := fun _ ω => receiverGain ω.1)
    hv (receiverNormal x b P hc hl hq hs k hk hpos v hv hvar)

lemma known_positive (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hk : Tendsto k atTop atTop)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov
      (fun t => (P (k i)).real {ω | knownZ (degree x (k i)) ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) := by
  have hh := calibrated_positive hc hl hq hs hk hpos v hv hvar
  apply hh.change_scale (a := fun i => knownScale x (k i)) (fun _ => by positivity)
  · filter_upwards [hk.eventually_gt_atTop 0] with i hi
    positivity
  have hp := Real.sqrt_pos.mpr hv
  have ht := hvar.sqrt.div_const (Real.sqrt v)
  rw [div_self hp.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with i hi
  exact (mul_div_mul_left _ _ (by positivity : Real.sqrt (k i) ≠ 0)).symm

lemma mean_grows (hc : comparable x b)
    (h : Tendsto (fun n => n*degree x n^2) atTop atTop) :
    Tendsto (fun n => n*degree x n) atTop atTop := by
  have ht := Real.tendsto_sqrt_atTop.comp h
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := degree_pos hc hn
  rw [Function.comp_apply,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hp.le]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) hp.le

end Fitting
end ReceiverTest
