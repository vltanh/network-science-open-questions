module

public import Entrance.ClockMoments

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u : ℝ}

def controlled (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (ω : Ω) :=
  ∀ᶠ k : ℕ in atTop, ∀ w ∈ Set.Icc (0:ℝ) ((k:ℝ)+1),
    |jumpPrefix c T (jumpCut c (k+1)) ω w - jumpPrefix c T (jumpCut c k) ω w| ≤ scale k

theorem version (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hs : Summable (fun i => c i^3)) :
    ∃ T' : Ω → ℕ → ℝ, T' =ᵐ[μ] T ∧ DriverLaw μ B T' c ∧ ∀ ω, controlled c T' ω := by
  have ha : ∀ᵐ ω ∂μ, controlled c T ω := cut_ae h hc hs
    (φ := fun k => jumpCut c (k+1)) fun k => (cut_strict hs (Nat.lt_succ_self k)).le
  obtain ⟨ω₀, h₀⟩ := ha.exists
  obtain ⟨S, hS, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let T' ω := if ω ∈ S then T ω₀ else T ω
  have he : T' =ᵐ[μ] T := by
    filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ S by simpa [ae_iff] using hz] with ω hω
    exact ite_eq_right hω
  refine ⟨T', he, ?_, ?_⟩
  · refine ⟨h.measurableB, h.continuousB, h.brownian,
      Measurable.ite hm measurable_const h.measurableT, ?_, ?_, h.independent.congr
        EventuallyEq.rfl he.symm⟩
    · intro i hi u hu
      refine Eq.trans (measureReal_congr ?_) (h.survival i hi u hu)
      filter_upwards [he] with ω hω
      simp [hω]
    · exact iIndepFun.congr (fun i => he.symm.fun_comp (fun z => z i)) h.clocks
  · intro ω
    by_cases hω : ω ∈ S
    · simpa only [controlled, jumpPrefix, T', hω, ↓reduceIte] using h₀
    · have hg : controlled c T ω := by_contra fun hf => hω (hS hf)
      simpa only [controlled, jumpPrefix, T', hω, ↓reduceIte] using hg

omit [MeasurableSpace Ω] in
theorem cut_limit {ω : Ω} (hg : controlled c T ω) (hu : 0 ≤ u) :
    Tendsto (fun k => jumpPrefix c T (jumpCut c k) ω u) atTop (𝓝 (jumpSum c T ω u)) := by
  let P k := jumpPrefix c T (jumpCut c k) ω u
  have hd : Summable (fun k => dist (P k) (P k.succ)) := by
    refine Summable.of_norm_bounded_eventually scale_sum ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hg, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)]
      with k hk hku
    simp only [Real.norm_eq_abs, abs_abs, dist_comm (P k), Real.dist_eq]
    exact hk u ⟨hu, hku.trans (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd)
  change Tendsto P atTop (𝓝 (liminf P atTop))
  rw [hx.liminf_eq]
  exact hx

theorem scale_step (k : ℕ) : 2 * scale (k+1) = scale k := by
  simp only [scale, pow_succ]
  ring

omit [MeasurableSpace Ω] in
theorem cut_uniform {ω : Ω} (hg : controlled c T ω) (u : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ w ∈ Set.Icc (0:ℝ) u,
      |jumpSum c T ω w - jumpPrefix c T (jumpCut c k) ω w| ≤ 2 * scale k := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop n, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)]
    with k hnk hku
  intro w hw
  let P l := jumpPrefix c T (jumpCut c l) ω w
  have he (l : ℕ) (hkl : k ≤ l) : |P l - P k| + 2 * scale l ≤ 2 * scale k := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      have hstep : |P (l+1) - P l| ≤ scale l :=
        hn l (hnk.trans hkl) w ⟨hw.1, (hw.2.trans hku).trans
          ((Nat.cast_le.mpr hkl).trans (le_add_of_nonneg_right zero_le_one))⟩
      rw [scale_step]
      linarith [abs_sub_le (P (l+1)) (P l) (P k)]
  apply le_of_tendsto ((cut_limit hg hw.1).sub (tendsto_const_nhds (x := P k))).abs
  filter_upwards [eventually_ge_atTop k] with l hl
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (scale_pos l).le)).trans (he l hl)

omit [IsProbabilityMeasure μ] in
theorem sum_upper (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ ω, controlled c T ω) (τ κ u : ℝ) (ω : Ω) :
    BddAbove (height B (jumpSum c T) τ κ ω '' Set.Icc 0 u) := by
  obtain ⟨k, hk⟩ := (cut_uniform (hg ω) u).exists
  obtain ⟨M, hM⟩ := prefix_upper h hc (jumpCut c k) τ κ u ω
  refine ⟨M + 2*scale k, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hm := hM (Set.mem_image_of_mem _ hw)
  have he := (abs_le.mp (hk w hw)).1
  unfold height at hm ⊢
  linarith

omit [MeasurableSpace Ω] in
theorem peak_gap {F G : Ω → ℝ → ℝ} {ω : Ω} {d : ℝ} (hu : 0 ≤ u)
    (hf : BddAbove (F ω '' Set.Icc 0 u)) (hg : BddAbove (G ω '' Set.Icc 0 u))
    (hd : ∀ w ∈ Set.Icc (0:ℝ) u, |F ω w - G ω w| ≤ d) :
    |peak F u ω - peak G u ω| ≤ d := by
  have h₁ : peak F u ω ≤ peak G u ω + d := by
    refine csSup_le ((Set.nonempty_Icc.mpr hu).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (sub_le_iff_le_add'.mp (abs_le.mp (hd w hw)).2).trans
      (add_le_add_left (le_csSup hg (Set.mem_image_of_mem _ hw)) _)
  have h₂ : peak G u ω ≤ peak F u ω + d := by
    refine csSup_le ((Set.nonempty_Icc.mpr hu).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hh : F ω w ≤ peak F u ω := le_csSup hf (Set.mem_image_of_mem _ hw)
    linarith [(abs_le.mp (hd w hw)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem peak_convergence (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ ω, controlled c T ω) (τ κ : ℝ) (hu : 0 ≤ u) (ω : Ω)
    {φ : ℕ → ℕ} (hd : ∀ᶠ k : ℕ in atTop, ∀ w ∈ Set.Icc (0:ℝ) ((k:ℝ)+1),
      |jumpPrefix c T (φ k) ω w - jumpPrefix c T (jumpCut c k) ω w| ≤ scale k) :
    Tendsto (fun k => peak (height B (jumpPrefix c T (φ k)) τ κ) u ω) atTop
      (𝓝 (peak (height B (jumpSum c T) τ κ) u ω)) := by
  have ht : Tendsto (fun k => 3 * scale k) atTop (𝓝 0) := by
    simpa using scale_sum.tendsto_atTop_zero.const_mul 3
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [cut_uniform (hg ω) u, hd, ht.eventually (gt_mem_nhds hε),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)] with k hk hd' he hku
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (peak_gap hu (prefix_upper h hc _ _ _ _ _)
    (sum_upper h hc hg _ _ _ _) ?_) he
  intro w hw
  have hkw := abs_le.mp (hk w hw)
  have hwk := abs_le.mp (hd' w ⟨hw.1, hw.2.trans (hku.trans (le_add_of_nonneg_right zero_le_one))⟩)
  unfold height
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem sum_peak_measurable (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ ω, controlled c T ω) (τ κ : ℝ) (hu : 0 ≤ u) :
    Measurable (peak (height B (jumpSum c T) τ κ) u) := by
  refine measurable_of_tendsto_metrizable
    (fun k => prefix_measurable h hc hu (jumpCut c k) τ κ) (tendsto_pi_nhds.mpr fun ω => ?_)
  exact peak_convergence h hc hg τ κ hu ω (Eventually.of_forall fun k _ _ => by
    simpa only [sub_self, abs_zero] using (scale_pos k).le)

theorem prefix_weak (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i^3)) (hg : ∀ ω, controlled c T ω)
    (τ κ : ℝ) (hu : 0 ≤ u) :
    WeakReal (fun m => μ.map (peak (height B (jumpPrefix c T m) τ κ) u))
      (μ.map (peak (height B (jumpSum c T) τ κ) u)) := by
  intro f hf hbound
  obtain ⟨C, hC⟩ := hbound
  let F m := peak (height B (jumpPrefix c T m) τ κ) u
  let G := peak (height B (jumpSum c T) τ κ) u
  have hF (m : ℕ) : Measurable (F m) := prefix_measurable h hc hu m τ κ
  have hG : Measurable G := sum_peak_measurable h hc hg τ κ hu
  have he (m : ℕ) : (∫ x, f x ∂μ.map (F m)) = ∫ ω, f (F m ω) ∂μ :=
    integral_map (hF m).aemeasurable hf.measurable.aestronglyMeasurable
  change Tendsto (fun m => ∫ x, f x ∂μ.map (F m)) atTop (𝓝 (∫ x, f x ∂μ.map G))
  simp_rw [he, integral_map hG.aemeasurable hf.measurable.aestronglyMeasurable]
  refine tendsto_def.mpr ?_
  intro U hU
  change ∀ᶠ m in atTop, (∫ ω, f (F m ω) ∂μ) ∈ U
  by_contra hfail
  obtain ⟨ρ, hρ, hρ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  let φ := ρ ∘ jumpCut c
  have ht : Tendsto (fun k => ∫ ω, f (F (φ k) ω) ∂μ) atTop (𝓝 (∫ ω, f (G ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k =>
      (hf.measurable.comp (hF (φ k))).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun k => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _
    · filter_upwards [cut_ae h hc hs (φ := φ) (fun k => hρ.id_le _)] with ω hω
      exact (hf.tendsto (G ω)).comp (peak_convergence h hc hg τ κ hu ω hω)
  obtain ⟨k,hk⟩ := (ht.eventually hU).exists
  exact hρ' (jumpCut c k) hk

theorem measurable_sum_at (c : ℕ → ℝ) (u : ℝ) :
    Measurable (fun z => jumpSum c id z u) :=
  Measurable.liminf fun k => measurable_jumps (range (jumpCut c k)) c u

omit [IsProbabilityMeasure μ] in
private theorem square_limit {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {b : ℕ → ℝ} {r : ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hm : Measurable Z)
    (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hb : ∀ᶠ n in atTop, (∫ ω, X n ω ^ 2 ∂μ) ≤ b n) (hr : 0 ≤ r)
    (hl : Tendsto b atTop (𝓝 r)) :
    Integrable (fun ω => Z ω ^ 2) μ ∧ (∫ ω, Z ω ^ 2 ∂μ) ≤ r := by
  let F n ω := ENNReal.ofReal (X n ω ^ 2)
  have hf (n : ℕ) : AEMeasurable (F n) μ := (hX n).integrable_sq.aemeasurable.ennreal_ofReal
  have he (ω : Ω) : ENNReal.ofReal (Z ω ^ 2) = liminf (fun n => F n ω) atTop :=
    (ENNReal.tendsto_ofReal ((ht ω).pow 2)).liminf_eq.symm
  have hlim : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤ ENNReal.ofReal r := by
    simp_rw [he]
    refine (lintegral_liminf_le' hf).trans ?_
    rw [← (ENNReal.tendsto_ofReal hl).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hb] with n hn
    have hn' : 0 ≤ᵐ[μ] (fun ω => X n ω ^ 2) := Eventually.of_forall fun ω => sq_nonneg _
    exact (ofReal_integral_eq_lintegral_ofReal (hX n).integrable_sq hn').symm.le.trans
      (ENNReal.ofReal_le_ofReal hn)
  have hz : 0 ≤ᵐ[μ] (fun ω => Z ω ^ 2) := Eventually.of_forall fun ω => sq_nonneg _
  have hi : Integrable (fun ω => Z ω ^ 2) μ :=
    ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hz).mpr
      (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hr).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hz).le.trans hlim)⟩

private theorem translated_square {Z : Ω → ℝ} (hz : MemLp Z 2 μ) (r : ℝ) :
    (∫ ω, (Z ω - r)^2 ∂μ) =
      (∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ)^2 + ((∫ ω, Z ω ∂μ)-r)^2 := by
  have he : (fun ω => (Z ω - r)^2) = fun ω => Z ω^2 - 2*r*Z ω + r^2 := by
    funext ω
    ring
  have hi := (hz.integrable (by norm_num)).const_mul (2*r)
  have his : Integrable (fun ω => Z ω ^ 2 - 2*r*Z ω) μ := hz.integrable_sq.sub hi
  rw [he, integral_add his (integrable_const _),
    integral_sub hz.integrable_sq hi, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Fatou's inequality for all translated squares fixes the mean of the limit. -/
theorem moments_limit {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {M V : ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hm : Measurable Z)
    (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hv : ∀ n, (∫ ω, X n ω^2 ∂μ) - (∫ ω, X n ω ∂μ)^2 ≤ V)
    (hn : 0 ≤ V) (hM : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 M)) :
    MemLp Z 2 μ ∧ (∫ ω, Z ω ∂μ) = M ∧ (∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ)^2 ≤ V := by
  have hr (r : ℝ) :
      Integrable (fun ω => (Z ω-r)^2) μ ∧ (∫ ω, (Z ω-r)^2 ∂μ) ≤ V+(M-r)^2 := by
    refine square_limit (X := fun n ω => X n ω-r) (fun n => (hX n).sub (memLp_const _))
      (hm.sub measurable_const) (fun ω => (ht ω).sub_const r) ?_ (by positivity)
      (((hM.sub_const r).pow 2).const_add V)
    refine Eventually.of_forall fun n => ?_
    rw [translated_square (hX n)]
    exact add_le_add (hv n) le_rfl
  have h₀ := hr 0
  simp only [sub_zero] at h₀
  have hz : MemLp Z 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h₀.1
  have hmean : (∫ ω, Z ω ∂μ) = M := by
    let K := V + M^2 - ∫ ω, Z ω ^ 2 ∂μ
    by_contra hne
    let r := (K+1)/(2*(M-∫ ω, Z ω ∂μ))
    have hr' := (hr r).2
    rw [translated_square hz] at hr'
    have he : r * (2*(M-∫ ω, Z ω ∂μ)) = K+1 :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hne)))
    unfold K at he
    linarith
  exact ⟨hz, hmean, by rw [hmean]; linarith [h₀.2]⟩

theorem tail_moments (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) (hg : ∀ ω, controlled c T ω)
    (m : ℕ) (hu : 0 ≤ u) :
    let Z := fun ω => jumpSum c T ω u - jumpPrefix c T m ω u
    Integrable Z μ ∧ Integrable (fun ω => Z ω ^ 2) μ ∧
    -(u^2 * jumpCubic c / 2) ≤ (∫ ω, Z ω ∂μ) ∧ (∫ ω, Z ω ∂μ) ≤ 0 ∧
    (∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ)^2 ≤ u * jumpCubic c := by
  intro Z
  let I k := range (jumpCut c k) \ range m
  let X (k : ℕ) ω := jumps (I k) c (T ω) u
  let M := - (jumpRate c u - ∑ i ∈ range m, penalty (c i) u)
  have hlarge : ∀ᶠ k in atTop, m ≤ jumpCut c k :=
    (cut_strict hs).tendsto_atTop.eventually (eventually_ge_atTop m)
  have hmean : Tendsto (fun k => ∫ ω, X k ω ∂μ) atTop (𝓝 M) := by
    have hsum := ((penalty_summable hu hc hs).hasSum.tendsto_sum_nat.comp
      (cut_strict hs).tendsto_atTop).sub_const (∑ i ∈ range m, penalty (c i) u)
    apply hsum.neg.congr'
    filter_upwards [hlarge] with k hk
    unfold X
    rw [jumps_mean h hc hu, sum_sdiff_eq_sub (range_mono hk)]
    rfl
  have ht (ω : Ω) : Tendsto (fun k => X k ω) atTop (𝓝 (Z ω)) := by
    refine ((cut_limit (hg ω) hu).sub_const (jumpPrefix c T m ω u)).congr' ?_
    filter_upwards [hlarge] with k hk
    exact (jumps_difference T c hk ω u).symm
  have hZ : Measurable Z := ((measurable_sum_at c u).comp h.measurableT).sub
    ((measurable_jumps (range m) c u).comp h.measurableT)
  have hC (k : ℕ) : ∑ i ∈ I k, c i ^ 3 ≤ jumpCubic c :=
    hs.sum_le_tsum _ fun i _ => pow_nonneg (hc i) _
  have hv (k : ℕ) : (∫ ω, X k ω ^ 2 ∂μ) - (∫ ω, X k ω ∂μ)^2 ≤ u * jumpCubic c :=
    (jumps_variance h hc hu _).trans (mul_le_mul_of_nonneg_left (hC k) hu)
  have hn : 0 ≤ jumpCubic c := tsum_nonneg fun i => pow_nonneg (hc i) _
  obtain ⟨hz, he, hvar⟩ := moments_limit (fun k => jumps_lp h (I k) u) hZ ht hv
    (mul_nonneg hu hn) hmean
  refine ⟨hz.integrable (by norm_num), hz.integrable_sq, ?_, ?_, hvar⟩
  · rw [he]
    refine ge_of_tendsto hmean (Eventually.of_forall fun k => ?_)
    refine le_trans ?_ (jumps_range h hc hu (I k)).1
    exact neg_le_neg (le_trans
      (mul_le_mul_of_nonneg_left (hC k) (by positivity)) (le_of_eq (by ring)))
  · rw [he]
    exact le_of_tendsto hmean (Eventually.of_forall fun k => (jumps_range h hc hu (I k)).2)

end Driver

end Entrance
