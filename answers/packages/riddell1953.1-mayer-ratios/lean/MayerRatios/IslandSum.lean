module

public import MayerRatios.IslandDefs
public import MayerRatios.RodsSeries

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Uniform

lemma bounded (A : Sites) : MeasurableSet (region A) ∧ volume (region A) < ⊤ := by
  induction A with
  | nil => simp [region]
  | cons p A ih =>
    let D := {x : Axis | x 0 ∈ Set.Ico p.1 p.2}
    have he : region (p :: A) = D ∪ region A := by
      ext x
      simp [region,D]
    have hd : MeasurableSet D := measurableSet_Ico.preimage (measurable_pi_apply 0)
    have hc : D ⊆ Set.Icc (fun _ : Fin 1 => p.1) (fun _ => p.2) := by
      intro x hx
      change x 0 ∈ Set.Ico p.1 p.2 at hx
      constructor
      · intro i
        rw [Subsingleton.elim i 0]
        exact hx.1
      intro i
      rw [Subsingleton.elim i 0]
      exact hx.2.le
    have h : volume D < ⊤ := (measure_mono hc).trans_lt isCompact_Icc.measure_lt_top
    rw [he]
    exact ⟨hd.union ih.1,(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h,ih.2⟩)⟩

lemma scale_finite (D : Set Axis) (hD : volume D < ⊤) (b : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal b • volume.restrict D) := by
  refine ⟨?_⟩
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD

/-- A constant density on each coordinate contributes its nth power to the product. -/
lemma scale_product (D : Set Axis) (hD : volume D < ⊤) (b : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ENNReal.ofReal b • volume.restrict D) =
      ENNReal.ofReal b ^ n • volume.restrict (Set.univ.pi (fun _ : Fin n => D)) := by
  let := scale_finite D hD b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.ne
  rw [show (volume : Measure (Fin n → Axis)) = Measure.pi (fun _ => volume) from volume_pi,
    Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  rw [smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

lemma box (D : Set Axis) (n : ℕ) (X : Fin n → Axis) (F : (Fin n → Axis) → ℝ) :
    (Set.univ.pi (fun _ : Fin n => D)).indicator F X = inside D X * F X := by
  by_cases h : ∀ i, X i ∈ D
  · have he : inside D X = 1 := prod_eq_one fun i _ => Set.indicator_of_mem (h i) _
    rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h),he,one_mul]
  rw [Set.indicator_of_notMem (mt Set.mem_univ_pi.mp h)]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have he : inside D X = 0 := prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
  rw [he,zero_mul]

lemma coefficient_scale (τ : Measure ℝ) {D : Set Axis} (hm : MeasurableSet D)
    (hD : volume D < ⊤) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    coefficient (ENNReal.ofReal b • volume.restrict D) τ none n =
      b^n * gasCoeff (thresholdGas τ) D n := by
  simp only [coefficient,before,implies_true,ite_true,gasCoeff]
  rw [scale_product D hD b n,integral_smul_measure,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb,smul_eq_mul,← integral_indicator (MeasurableSet.univ_pi fun _ => hm)]
  simp_rw [box,mul_div_assoc]

end Uniform

/-- The gas with uniformly scaled activity measure on the union of the intervals. -/
theorem uniformSum {τ : Measure ℝ} (ht : Thresholds 1 τ) (A : Sites) (b : ℝ)
    (hb : 0 ≤ b) :
    IsFiniteMeasure (volume.restrict (region A)) ∧ ∀ z : ℂ,
      grand (ENNReal.ofReal b • volume.restrict (region A)) τ none z =
        gasSum (thresholdGas τ) (region A) (b*z) := by
  obtain ⟨hm,hD⟩ := Uniform.bounded A
  refine ⟨isFiniteMeasure_restrict.mpr hD.ne,fun z => ?_⟩
  let μ := ENNReal.ofReal b • volume.restrict (region A)
  let : IsFiniteMeasure μ := Uniform.scale_finite _ hD b
  have hs := (Finite.gas_summable _ _ (power_bound (μ := μ) ht none) z).hasSum
  symm
  refine HasSum.tsum_eq (hs.congr_fun fun n => ?_)
  dsimp only [μ]
  rw [Uniform.coefficient_scale τ hm hD hb,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  ring

end
end MayerRatios.Rods.Islands
