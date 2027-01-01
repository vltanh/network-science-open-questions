module

public import Entrance.Copies
public import Entrance.ExpLaw

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Fluctuation

open Signs

variable {n : ℕ} {y : Row n}

private theorem integrable_gap (hy : ∀ i, 0 < y i) :
    Integrable (gap y) ((clocks y).prod (clocks y)) := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  refine (integrable_const ((2 * ∑ i, |y i|)^2)).mono'
    (measurable_gap y).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gap_nonneg _ _)]
    exact gap_le _ _

private theorem integrable_section (hy : ∀ i, 0 < y i) (a : Row n) :
    Integrable (fun b => gap y (a,b)) (clocks y) := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  have hm : Measurable fun b => gap y (a,b) :=
    (measurable_gap y).comp (measurable_const.prodMk measurable_id)
  refine (integrable_const ((2 * ∑ i, |y i|)^2)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gap_nonneg _ _)]
    exact gap_le _ _

private theorem expected_gap (hy : ∀ i, 0 < y i) :
    (∫ z, gap y z ∂(clocks y).prod (clocks y)) ≤ 128 * size y := by
  let : ∀ i, IsProbabilityMeasure (marginals y i) :=
    fun i => ProbabilityTheory.isProbabilityMeasure_expMeasure (hy i)
  let μ := clocks y
  let m := (Fintype.card (Mask n) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨hi, hb⟩ := mean_budget hy
  have hmix := fun σ => mix_integrable (marginals y) σ (integrable_gap hy)
  have h := integral_mono (integrable_finsetSum univ (fun σ _ => hmix σ))
    (((hi.comp_fst μ).add (hi.comp_snd μ)).const_mul (32*m)) (gap_sum y)
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ (fun σ _ => hmix σ), integral_const_mul,
    integral_add (hi.comp_fst μ) (hi.comp_snd μ), integral_fun_fst, integral_fun_snd,
    probReal_univ, one_smul] at h
  simp_rw [mix_integral (marginals y), sum_const, card_univ, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hm
  change m * (∫ z, gap y z ∂μ.prod μ) ≤ 32*m *
    ((∫ a, budget y a ∂μ) + (∫ a, budget y a ∂μ)) at h
  change (∫ a, budget y a ∂μ) ≤ 2 * size y at hb
  linarith only [h, mul_le_mul_of_nonneg_left hb hm.le]

/-- The root mean squared discrepancy against an independent copy controls
every centered workload on the interval. -/
def error (y a : Row n) := Real.sqrt (∫ b, gap y (a,b) ∂clocks y)

theorem error_controls (hy : ∀ i, 0 < y i) (a : Row n) {u : ℝ} (hu : u ∈ Set.Icc (1/2:ℝ) 2) :
    |work y a u - ∑ i, y i * (1 - Real.exp (-(u*y i)))| ≤ error y a := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  obtain ⟨hi, he⟩ := mean_work hy (show 0 ≤ u by linarith [hu.1])
  let d := work y a u - ∑ i, y i * (1 - Real.exp (-(u*y i)))
  let f := fun b => work y a u - work y b u
  have hf : Integrable f (clocks y) := (integrable_const _).sub hi
  have hm : (∫ b, f b ∂clocks y) = d := by
    unfold f d
    rw [integral_sub (integrable_const _) hi, integral_const, he, probReal_univ, one_smul]
  have hl : ∀ b, 2*d * f b - d^2 ≤ gap y (a,b) := by
    intro b
    have hb : (f b)^2 ≤ gap y (a,b) := le_gap y (a,b) hu
    linarith only [hb, sq_nonneg (f b - d)]
  have h := integral_mono ((hf.const_mul (2*d)).sub (integrable_const (d^2)))
    (integrable_section hy a) hl
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.const_mul _) (integrable_const _), integral_const_mul, hm,
    integral_const, probReal_univ, one_smul] at h
  change |d| ≤ Real.sqrt (∫ b, gap y (a,b) ∂clocks y)
  exact Real.abs_le_sqrt (by linarith)

theorem error_moment (hy : ∀ i, 0 < y i) :
    Integrable (fun a => error y a ^ 2) (clocks y) ∧
      (∫ a, error y a ^ 2 ∂clocks y) ≤ 128 * size y := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  have he : (fun a => error y a ^ 2) = fun a => ∫ b, gap y (a,b) ∂clocks y := by
    funext a
    exact Real.sq_sqrt (integral_nonneg fun b => gap_nonneg _ _)
  rw [he]
  exact ⟨(integrable_gap hy).integral_prod_left,
    (integral_prod _ (integrable_gap hy)).symm.le.trans (expected_gap hy)⟩

end Fluctuation

end Entrance
