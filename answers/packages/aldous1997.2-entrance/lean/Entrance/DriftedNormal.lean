module

public import Entrance.Driver

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

theorem pureLaw [IsProbabilityMeasure μ] (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : IsPreBrownianReal (fun w ω => B ω w) μ) :
    DriverLaw μ B (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨hm, hc, hb, measurable_const, fun i hi => (lt_irrefl _ hi).elim,
    ?_, indepFun_const_right _ _⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hs : ∀ i ∈ S, 0 ∈ sets i
  · have he : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
      ext ω
      simpa using hs
    rw [he, measure_univ, prod_eq_one]
    intro i hi
    simp [hs i hi]
  · obtain ⟨i, hi, h⟩ := not_forall₂.mp hs
    have he : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.notMem_empty, iff_false]
      exact fun hx => h (hx i hi)
    rw [he, measure_empty]
    exact (prod_eq_zero hi (by simp [h])).symm

def line (B : Ω → ℝ → ℝ) (a : ℝ) (ω : Ω) (w : ℝ) := -B ω w - a*w

theorem line_cont (h : DriverLaw μ B T c) (a : ℝ) (ω : Ω) : Continuous (line B a ω) := by
  have := h.continuousB ω
  unfold line
  fun_prop

theorem line_meas (h : DriverLaw μ B T c) (a w : ℝ) :
    Measurable (fun ω => line B a ω w) :=
  h.measurableB.eval.neg.sub measurable_const

theorem line_law (h : DriverLaw μ B T c) (hu : 0 ≤ u) (a : ℝ) :
    HasLaw (fun ω => line B a ω u) (gaussianReal (-(a*u)) ⟨u,hu⟩) μ := by
  have hl := gaussianReal_sub_const (h.brownian.neg.hasLaw_eval ⟨u,hu⟩) (a*u)
  rw [zero_sub] at hl
  exact hl

theorem increment_law (h : DriverLaw μ B T c) (hv : 0 ≤ v) (hvu : v ≤ u) (a : ℝ) :
    HasLaw (fun ω => line B a ω u - line B a ω v)
      (gaussianReal (-(a*(u-v))) ⟨u-v,sub_nonneg.mpr hvu⟩) μ := by
  have hl := gaussianReal_sub_const (h.brownian.neg.hasLaw_sub ⟨u,hv.trans hvu⟩ ⟨v,hv⟩)
    (a*(u-v))
  have he : nndist u v = NNReal.mk (u-v) (sub_nonneg.mpr hvu) := by
    ext
    simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]
  have hfun : (fun ω => line B a ω u - line B a ω v) =
      fun ω => (-B ω u - -B ω v) - a*(u-v) := by ext; unfold line; ring
  rw [hfun]
  rw [zero_sub, he] at hl
  exact hl

theorem atomless (h : DriverLaw μ B T c) (hu : 0 < u) (a r : ℝ) :
    ∀ᵐ ω ∂μ, line B a ω u ≠ r := by
  have hl := line_law h hu.le a
  have := nullSingletonClass_gaussianReal (μ := -(a*u))
    (show (⟨u,hu.le⟩ : ℝ≥0) ≠ 0 from ne_of_gt hu)
  rw [ae_iff]
  have he : {ω | ¬ line B a ω u ≠ r} = (fun ω => line B a ω u) ⁻¹' {r} := by ext; simp
  rw [he, ← Measure.map_apply (line_meas h _ _) (measurableSet_singleton r), hl.map_eq]
  exact measure_singleton r

/-- A signed test comparing the terminal deficit with the tilted terminal excess. -/
def balance (a : ℝ) (J : Set ℝ) (x : ℝ) :=
  J.indicator (fun _ => (1:ℝ)) (-x) - J.indicator (fun y => Real.exp (2*a*y)) x

theorem balance_meas {J : Set ℝ} (hJ : MeasurableSet J) (a : ℝ) :
    Measurable (balance a J) :=
  ((measurable_const.indicator hJ).comp measurable_neg).sub
    (Measurable.indicator (by fun_prop) hJ)

theorem balance_zero {J : Set ℝ} (hJ : J ⊆ Set.Ioi 0) (a : ℝ) : balance a J 0 = 0 := by
  have h : (0:ℝ) ∉ J := fun h => (lt_irrefl _ (hJ h)).elim
  simp [balance, h]

theorem int_of_law {X g : Ω → ℝ} {f : ℝ → ℝ} {ν : Measure ℝ}
    (h : HasLaw X ν μ) (hf : Measurable f) (hi : Integrable f ν)
    (he : g = f ∘ X) : Integrable g μ := by
  rw [he, ← integrable_map_measure hf.aestronglyMeasurable h.aemeasurable, h.map_eq]
  exact hi

theorem balance_int {J : Set ℝ} (hJ : MeasurableSet J) (a m : ℝ) (v : ℝ≥0) :
    Integrable (balance a J) (gaussianReal m v) := by
  have h : Integrable (J.indicator (fun _ => (1 : ℝ)) ∘ Neg.neg) (gaussianReal m v) := by
    convert (integrable_const (μ := gaussianReal m v) (1 : ℝ)).indicator
      (measurable_neg hJ) using 1
    ext x
    simp [Function.comp, Set.indicator]
  exact h.sub ((integrable_exp_mul_gaussianReal (2*a)).indicator hJ)

theorem density_flip {v : ℝ≥0} (hv : v ≠ 0) (a x : ℝ) :
    gaussianPDFReal (-(a*v)) v (-x) =
      gaussianPDFReal (-(a*v)) v x * Real.exp (2*a*x) := by
  have h : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  unfold gaussianPDFReal
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem balance_cancels {J : Set ℝ} (hJ : MeasurableSet J) (a : ℝ) (v : ℝ≥0) :
    (∫ z, balance a J z ∂gaussianReal (-(a*v)) v) = 0 := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var, balance, Set.indicator]
  let ν := gaussianReal (-(a*v)) v
  let f := fun x : ℝ => J.indicator (fun _ => (1:ℝ)) (-x)
  let g := J.indicator (fun z => Real.exp (2*a*z))
  have hi : Integrable g ν := (integrable_exp_mul_gaussianReal (2*a)).indicator hJ
  have hi' : Integrable f ν := by
    convert (integrable_const (μ := ν) (1:ℝ)).indicator (measurable_neg hJ) using 1
    ext
    simp [f, Set.indicator]
  change (∫ z, f z - g z ∂ν) = 0
  rw [integral_sub hi' hi, sub_eq_zero]
  unfold ν
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_neg_eq_self (fun x => gaussianPDFReal (-(a*v)) v x • f x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [density_flip hv, smul_eq_mul, f, g, Set.indicator, mul_ite]

theorem balance_increment (h : DriverLaw μ B T c) {J : Set ℝ} (hJ : MeasurableSet J)
    (a : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    let X := fun ω => line B a ω u - line B a ω v
    Integrable (balance a J ∘ X) μ ∧ (∫ ω, (balance a J ∘ X) ω ∂μ) = 0 := by
  intro X
  have hl := increment_law h hv hvu a
  refine ⟨int_of_law hl (balance_meas hJ a) (balance_int hJ _ _ _) rfl, ?_⟩
  rw [hl.integral_comp (balance_meas hJ a).aestronglyMeasurable]
  exact balance_cancels hJ a ⟨u-v, sub_nonneg.mpr hvu⟩

end Wiener
end Entrance
