module

public import Entrance.GridReflection

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

abbrev Mesh := Finset (Option ℚ)
def nodes (u : ℝ) (M : Mesh) := M.image (sample u)

theorem valid (hu : 0 ≤ u) (M : Mesh) (w : ℝ) (hw : w ∈ nodes u M) :
    w ∈ Set.Icc (0:ℝ) u := by
  obtain ⟨q, _, rfl⟩ := mem_image.mp hw
  exact sample_mem hu q

theorem overshoot {X : ℝ → ℝ} (hc : Continuous X) (h₀ : X 0 ≤ z)
    (hH : ∃ w ∈ Set.Icc (0:ℝ) u, z < X w) :
    Tendsto (fun M : Mesh => X (first X z u (nodes u M))) atTop (𝓝 z) := by
  obtain ⟨w,hw,hz⟩ := hH
  rw [Metric.tendsto_nhds]
  intro ε hε
  let y := min (X w) (z+ε)
  have hy : z < y := lt_min hz (lt_add_of_pos_right z hε)
  let S := Set.Icc (0:ℝ) u ∩ X ⁻¹' Set.Ici y
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨v,hv,hl⟩ := hS.exists_isLeast ⟨w,hw,min_le_left _ _⟩
  have hv₁ : y ≤ X v := hv.2
  have hv₀ : 0 < v := by
    refine lt_of_le_of_ne hv.1.1 ?_
    intro he
    rw [← he] at hv₁
    linarith
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := v))
    _ (sub_pos.mpr (hy.trans_le hv₁))
  obtain ⟨q,hq,hqv⟩ := exists_rat_btwn (max_lt hv₀ (sub_lt_self v hδ))
  obtain ⟨hq₀,hqδ⟩ := max_lt_iff.mp hq
  have hqz : z < X q := by
    have hp := hclose (x := q) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqv)]; linarith)
    rw [Real.dist_eq, abs_lt] at hp
    linarith
  filter_upwards [eventually_ge_atTop ({some q} : Mesh)] with M hM
  have hmem : (q:ℝ) ∈ nodes u M := mem_image.mpr
    ⟨some q,hM (mem_singleton_self _), by
      rw [sample, min_eq_right (hqv.le.trans hv.1.2), max_eq_right hq₀.le]⟩
  have hh := first_hit (X := X) (u := u) (D := nodes u M) (z := z) ⟨q,hmem,hqz⟩
  have hlow : X (first X z u (nodes u M)) < y := by
    apply lt_of_not_ge
    intro bad
    exact (not_lt.mpr (hl (show first X z u (nodes u M) ∈ S from
      ⟨valid (hw.1.trans hw.2) _ _ hh.1,bad⟩))) ((hh.2.2 q hmem hqz).trans_lt hqv)
  change dist (X (first X z u (nodes u M))) z < ε
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hh.2.1), sub_lt_iff_lt_add']
  exact hlow.trans_le (min_le_right _ _)

omit [MeasurableSpace Ω] in
theorem grid_tendsto {J : Set ℝ} (hpos : J ⊆ Set.Ioi 0) (X : Ω → ℝ → ℝ)
    {ω : Ω} (hu : 0 ≤ u) (hc : Continuous (X ω)) (h₀ : X ω 0 ≤ z)
    (h : ContinuousAt (balance a J) (X ω u - z)) :
    Tendsto (fun M : Mesh => onGrid X z u a J (nodes u M) ω) atTop
      (𝓝 ((crosses X z u).indicator (fun b => balance a J (X b u - z)) ω)) := by
  by_cases hh : ω ∈ crosses X z u
  · rw [Set.indicator_of_mem hh]
    exact h.tendsto.comp (tendsto_const_nhds.sub (overshoot hc h₀ hh))
  · rw [Set.indicator_of_notMem hh]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun M => ?_)
    have hm : ¬ ∃ w ∈ nodes u M, z < X ω w := by
      rintro ⟨w, hw, hz⟩
      exact hh ⟨w, valid hu _ w hw, hz⟩
    simp only [onGrid, first_miss hm, sub_self, balance_zero hpos]

def envelope (a z x : ℝ) := 2 + Real.exp (2*a*(x-z))

omit [MeasurableSpace Ω] in
theorem bounded {J : Set ℝ} (hpos : J ⊆ Set.Ioi 0) (X : Ω → ℝ → ℝ)
    (ω : Ω) (D : Finset ℝ) (u z a : ℝ) :
    ‖onGrid X z u a J D ω‖ ≤ envelope a z (X ω u) := by
  have hp := Real.exp_pos (2*a*(X ω u-z))
  by_cases hh : ∃ w ∈ D, z < X ω w
  · let x := X ω u - X ω (first (X ω) z u D)
    have hx : x ≤ X ω u - z := sub_le_sub_left (first_hit (u := u) hh).2.1.le _
    have h₁ : ‖J.indicator (fun _ => (1:ℝ)) (-x)‖ ≤ 1 := by
      by_cases hn : -x ∈ J <;> simp [Set.indicator, hn]
    have h₂ : ‖J.indicator (fun y => Real.exp (2*a*y)) x‖ ≤
        1 + Real.exp (2*a*(X ω u-z)) := by
      by_cases hm : x ∈ J
      · rw [Set.indicator_of_mem hm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases le_total a 0 with ha | ha
        · have hp' := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*a ≤ 0) (le_of_lt (hpos hm)))
          linarith
        · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx
            (mul_nonneg (by norm_num) ha : 0 ≤ 2*a))]
      · rw [Set.indicator_of_notMem hm, norm_zero]
        linarith
    unfold onGrid balance
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by unfold envelope; linarith))
  · simp only [onGrid, first_miss hh, sub_self, balance_zero hpos, norm_zero, envelope]
    linarith

theorem envelope_int [IsFiniteMeasure μ] (h : DriverLaw μ B T c) (hu : 0 ≤ u) (a z : ℝ) :
    Integrable (fun ω => envelope a z (line B a ω u)) μ := by
  have hl := gaussianReal_sub_const (line_law h hu a) z
  have hi := int_of_law (g := fun ω => Real.exp (2*a*(line B a ω u-z))) hl
    (by fun_prop : Measurable (fun x : ℝ => Real.exp (2*a*x)))
    (integrable_exp_mul_gaussianReal _) rfl
  exact (integrable_const _).add hi

theorem passage [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {J : Set ℝ} (hJ : MeasurableSet J) (hpos : J ⊆ Set.Ioi 0) (hu : 0 < u) (hz : 0 < z)
    (hc : ∀ᵐ ω ∂μ, ContinuousAt (balance a J) (line B a ω u - z)) :
    (∫ ω in crosses (line B a) z u, balance a J (line B a ω u - z) ∂μ) = 0 := by
  let H := crosses (line B a) z u
  let X := fun M : Mesh => onGrid (line B a) z u a J (nodes u M)
  let F := H.indicator (fun ω => balance a J (line B a ω u - z))
  have hH : MeasurableSet H := crosses_measurable hu.le
    (fun w _ => line_meas h _ _) (fun ω _ _ => (line_cont h _ ω).continuousWithinAt)
  have hi (M : Mesh) : Integrable (X M) μ ∧ (∫ ω, X M ω ∂μ) = 0 :=
    finite_balance h hJ hpos a z (valid hu.le M)
  have ht : Tendsto (fun M => ∫ ω, X M ω ∂μ) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => envelope a z (line B a ω u))
      (Eventually.of_forall fun M => (hi M).1.aestronglyMeasurable)
      (Eventually.of_forall fun M => Eventually.of_forall fun ω =>
        bounded hpos _ _ _ _ _ _) (envelope_int h hu.le a z) ?_
    filter_upwards [hc, h.brownian.eval_zero_ae_eq_zero] with ω hw h0
    apply grid_tendsto hpos _ hu.le (line_cont h _ ω) _ hw
    change B ω 0 = 0 at h0
    simpa [line, h0] using hz.le
  have ht' : Tendsto (fun M => ∫ ω, X M ω ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun M => (hi M).2.symm)
  rw [← integral_indicator hH]
  exact tendsto_nhds_unique ht ht'

end Wiener
end Entrance
