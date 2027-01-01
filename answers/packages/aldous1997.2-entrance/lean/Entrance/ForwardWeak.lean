module

public import Entrance.ForwardLimit

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Estimates Fluctuation

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℝ → ℝ} {t : ℝ} {f : MassSpace → ℝ} {K : ℝ}

lemma continuous_test (hK : 0 < K) (hf : ∀ z w, |f z - f w| ≤ K * delta z w) :
    Continuous f := by
  refine LipschitzWith.continuous (K := ⟨K,hK.le⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro z w
  rw [Real.dist_eq]
  exact (hf z w).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)

lemma test_finite {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    {T : ℝ} (hT : 0 < T) (k : ℕ)
    (hb : ∃ C : ℝ, ∀ z, |f z| ≤ C) (hK : 0 < K)
    (hf : ∀ z w, |f z - f w| ≤ K * delta z w) :
    |f (sorted z) - ∫ a, f (sample T k (work z a)) ∂clocks z| ≤
      K * ∫ a, delta (sorted z) (sample T k (work z a)) ∂clocks z := by
  let := is_prob hz
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  have hm := measurable_sample (work z) (fun _ _ =>
    measurable_work z (a := id) (fun i => measurable_pi_apply i) measurable_const) hT k
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (fun a => f (sample T k (work z a))) (clocks z) :=
    Integrable.of_bound (((continuous_test hK hf).measurable.comp hm).aestronglyMeasurable)
      C (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC _)
  have hc : f (sorted z) = ∫ _a : Row n, f (sorted z) ∂clocks z := by simp
  rw [hc,← integral_sub (integrable_const _) hi,← integral_const_mul]
  apply (abs_integral_le_integral_abs ..).trans
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((delta_int hz hT k).const_mul _) (Eventually.of_forall fun _ => hf _ _)

lemma compare_test (A : GraphArray) (r : ℕ) (S : Scheme t) (j : ℕ)
    (hb : ∃ C : ℝ, ∀ z, |f z| ≤ C) (hK : 0 < K)
    (hf : ∀ z w, |f z - f w| ≤ K * delta z w) :
    |(∑ G, A.ν r G * f (masses (A.x r) G)) -
      experiment A r (fun _ Y => f (S.approx j Y))| ≤ K * risk A r (S.T j) (S.k j) := by
  unfold risk experiment
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((A.edges r).1 G),mul_left_comm K]
  exact mul_le_mul_of_nonneg_left
    (test_finite (row_pos A r G) (S.pos j) (S.k j) hb hK hf) ((A.edges r).1 G)

lemma finite_limit (H : SamplingLaw μ M t) (S : Scheme t) {A : GraphArray}
    (ha : Scaling A t) (j : ℕ) (hb : ∃ C : ℝ, ∀ z, |f z| ≤ C) (hf : Continuous f) :
    Tendsto (fun r => experiment A r (fun _ Y => f (S.approx j Y))) atTop
      (𝓝 (∫ ω, f (S.approx j (M ω)) ∂μ)) := by
  obtain ⟨C,hC⟩ := hb
  exact H.law A ha _ _ (levels_pos (S.pos j)) _
    (hf.comp (sample_cont (S.k j))) ⟨C,fun _ => hC _⟩

lemma limit_test [IsProbabilityMeasure μ] (H : SamplingLaw μ M t) (S : Scheme t)
    {Z : Ω → MassSpace} (hz : ∀ᵐ ω ∂μ, Tendsto (fun j => S.approx j (M ω)) atTop (𝓝 (Z ω)))
    (hb : ∃ C : ℝ, ∀ z, |f z| ≤ C) (hf : Continuous f) :
    Tendsto (fun j => ∫ ω, f (S.approx j (M ω)) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  obtain ⟨C,hC⟩ := hb
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => (hf.measurable.comp
      (measurable_sample M H.eval (S.pos j) (S.k j))).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hC _
  exact hz.mono fun ω hω => (hf.tendsto _).comp hω

/-- Approximate each bounded Lipschitz integral by a fixed grid of marks. See `lem:samplelimit`. -/
lemma mass_from_samples [IsProbabilityMeasure μ] (H : SamplingLaw μ M t) (S : Scheme t)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (hz : ∀ᵐ ω ∂μ, Tendsto (fun j => S.approx j (M ω)) atTop (𝓝 (Z ω)))
    (A : GraphArray) (ha : Scaling A t) :
    letI := borel MassSpace
    MassLimit A (μ.map Z) := by
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  let : IsProbabilityMeasure (μ.map Z) := ⟨by
    rw [Measure.map_apply hZ MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply boundedLipTransfer
  rintro f hb ⟨K,hK,hf⟩
  have hfc := continuous_test hK hf
  rw [integral_map hZ.aemeasurable hfc.aestronglyMeasurable]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  have hl : Tendsto (fun j => K*(5*tol j)) atTop (𝓝 0) := by
    simpa using (tol_sum.tendsto_atTop_zero.const_mul 5).const_mul K
  obtain ⟨j,h₁,h₂⟩ := ((hl.eventually_lt_const hε').and
    (Metric.tendsto_nhds.mp (limit_test H S hz hb hfc) _ hε')).exists
  filter_upwards [S.estimate A ha j,
    Metric.tendsto_nhds.mp (finite_limit H S ha j hb hfc) _ hε'] with r hr h₃
  let y := experiment A r (fun _ Y => f (S.approx j Y))
  let z := ∫ ω, f (S.approx j (M ω)) ∂μ
  have h₄ : dist (∑ G, A.ν r G * f (masses (A.x r) G)) y < ε / 3 := by
    rw [Real.dist_eq]
    exact (compare_test A r S j hb hK hf).trans_lt
      ((mul_le_mul_of_nonneg_left hr hK.le).trans_lt h₁)
  exact (dist_triangle _ y _).trans_lt ((add_lt_add h₄
    ((dist_triangle y z _).trans_lt (add_lt_add h₃ h₂))).trans_eq (by ring))

/-- The ranked excursion law from marked observations at finite sets of levels. -/
theorem recover [IsProbabilityMeasure μ] {X : Ω → ℝ → ℝ}
    (H : SamplingLaw μ (fun ω => passage (X ω)) t)
    (hp : ∀ᵐ ω ∂μ, RegularPath (X ω)) :
    letI := borel MassSpace
    ∃ Z : Ω → MassSpace, Measurable Z ∧ (∀ᵐ ω ∂μ, Excursions (X ω) (Z ω)) ∧
      ∀ A : GraphArray, Scaling A t → MassLimit A (μ.map Z) := by
  obtain ⟨S⟩ := scheme_exists H
  obtain ⟨Z,hZ,hz⟩ := sampleLimit H S
  exact ⟨Z,hZ,(hp.and hz).mono fun ω hω =>
    sampleExcursions _ hω.1 S.T S.k S.large S.count S.mesh (Z ω) hω.2,
    mass_from_samples H S Z hZ hz⟩

end Forward
end Entrance
