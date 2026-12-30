module

public import StarDegree.Defs

@[expose] public section
open MeasureTheory Filter Set Function Topology
open scoped Classical
noncomputable section

namespace StarDegree

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → Ω → ℝ}

/-- Almost all rows are integrable and the degree lies in the unit interval. See `lem:rows`. -/
theorem rows (h : KernelOK μ W) :
    AEStronglyMeasurable (degree μ W) μ ∧
    ∀ᵐ x ∂μ, Integrable (W x) μ ∧ degree μ W x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨h.1.integral_prod_right', ?_⟩
  filter_upwards [h.1.prodMk_left, Measure.ae_ae_of_ae_prod h.2] with x hm hx
  have hi : Integrable (W x) μ := by
    apply Integrable.of_bound hm 1
    filter_upwards [hx] with y hy
    change ‖W x y‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  refine ⟨hi, integral_nonneg_of_ae (hx.mono fun y hy => hy.1), ?_⟩
  have hu := integral_mono_ae hi (integrable_const (1 : ℝ)) (hx.mono fun y hy => hy.2)
  simpa [degree] using hu

/-- Essential endpoints bound the degree on a full measure set. See `lem:range`. -/
theorem brackets (h : KernelOK μ W) :
    0 ≤ essInf (degree μ W) μ ∧
    (∀ᵐ x ∂μ, degree μ W x ∈ Icc (essInf (degree μ W) μ) (essSup (degree μ W) μ)) ∧
    essSup (degree μ W) μ ≤ 1 := by
  have hd := (rows h).2.mono fun x hx => hx.2
  have ha := hd.mono fun x hx => hx.1
  have hb := hd.mono fun x hx => hx.2
  have lo := isBoundedUnder_of_eventually_ge ha
  have up := isBoundedUnder_of_eventually_le hb
  refine ⟨le_essInf_of_ae_le 0 ha up.isCobounded_ge, ?_,
    essSup_le_of_ae_le 1 hb lo.isCobounded_le⟩
  exact (ae_essInf_le lo).and (ae_le_essSup up)

/-- Replace the neighbor degree by its essential endpoints. See `lem:envelope`. -/
theorem envelope (h : KernelOK μ W) (p : ℕ) :
    ∀ᵐ x ∂μ, profile μ W p x ∈ Icc
      (degree μ W x ^ p + p * (degree μ W x * essInf (degree μ W) μ ^ (p-1)))
      (degree μ W x ^ p + p * (degree μ W x * essSup (degree μ W) μ ^ (p-1))) := by
  obtain ⟨hm, hr⟩ := rows h
  obtain ⟨ha, hd, _⟩ := brackets h
  filter_upwards [hr, Measure.ae_ae_of_ae_prod h.2] with x hx row
  have hi : Integrable (fun y => W x y * degree μ W y ^ (p-1)) μ := by
    apply Integrable.of_bound (hx.1.aestronglyMeasurable.mul (hm.pow _)) 1
    filter_upwards [hr, row] with y hy wy
    have pos := mul_nonneg wy.1 (pow_nonneg hy.2.1 (p-1))
    change ‖W x y * degree μ W y ^ (p-1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg pos]
    exact (mul_le_of_le_one_right wy.1 (pow_le_one₀ hy.2.1 hy.2.2)).trans wy.2
  unfold profile
  constructor
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p))
    rw [degree, ← integral_mul_const]
    apply integral_mono_ae (hx.1.mul_const _) hi
    filter_upwards [row, hd] with y hy dy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha dy.1 _) hy.1
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p))
    rw [degree, ← integral_mul_const]
    apply integral_mono_ae hi (hx.1.mul_const _)
    filter_upwards [row, hd] with y hy dy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans dy.1) dy.2 _) hy.1

/-- Lower and upper estimates pass to opposite essential endpoints. See `thm:endpoints`. -/
theorem endpoints (h : KernelOK μ W) (p : ℕ) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W p x ∈ Icc l u) :
    let a := essInf (degree μ W) μ
    let b := essSup (degree μ W) μ
    b ^ p + p * (b * a ^ (p-1)) ≤ u ∧ l ≤ a ^ p + p * (a * b ^ (p-1)) := by
  have hd := (rows h).2.mono fun x hx => hx.2
  have lo := isBoundedUnder_of_eventually_ge (hd.mono fun x hx => hx.1)
  have up := isBoundedUnder_of_eventually_le (hd.mono fun x hx => hx.2)
  intro a b
  constructor
  · have closed : IsClosed {v : ℝ | v ^ p + p * (v * a ^ (p-1)) ≤ u} :=
      isClosed_le (by fun_prop) continuous_const
    apply closed.mem_of_mapClusterPt (MapClusterPt.limsup lo.isCobounded_le up)
    filter_upwards [envelope h p, hf] with x hx fx using hx.1.trans fx.2
  · have closed : IsClosed {v : ℝ | l ≤ v ^ p + p * (v * b ^ (p-1))} :=
      isClosed_le continuous_const (by fun_prop)
    apply closed.mem_of_mapClusterPt (MapClusterPt.liminf up.isCobounded_ge lo)
    filter_upwards [envelope h p, hf] with x hx fx using fx.1.trans hx.2

end StarDegree
