module

public import Entrance.LineMaximum

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem interval_cont {x y l r : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousAt f x) (h : f x = y) (hl : y ≠ l) (hr : y ≠ r) :
    ∀ᶠ a in 𝓝 x, f a ∈ Set.Ioc l r ↔ y ∈ Set.Ioc l r := by
  filter_upwards [compare_near hc h hl, compare_near hc h hr] with a h₁ h₂
  simp only [Set.mem_Ioc, ← not_lt, h₁, h₂]

theorem density_integral (m : ℝ) (hu : 0 < u) (J : Set ℝ) :
    (gaussianReal m ⟨u,hu.le⟩).real J = ∫ y in J, gaussianPDFReal m ⟨u,hu.le⟩ y := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m (v := ⟨u,hu.le⟩) (ne_of_gt hu)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)

theorem shift_strip (m z : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).real (Set.Ioc z (z+1)) =
      (gaussianReal (m-z) v).real (Set.Ioc 0 1) := by
  rw [← gaussianReal_map_sub_const, map_measureReal_apply (by fun_prop) measurableSet_Ioc]
  congr 1
  ext
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> intro h <;> constructor <;> linarith

theorem strip_identity [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    (hu : 0 < u) (hz : 0 < z) (a : ℝ) :
    let J := Set.Ioc z (z+1)
    let S := {ω | z - line B a ω u ∈ J} \ crosses (line B a) z u
    μ.real S = ∫ y in Set.Ioc (0:ℝ) 1, gaussianPDFReal (a*u) ⟨u,hu.le⟩ y -
      Real.exp (-(2*a*z)) * gaussianPDFReal (a*u-2*z) ⟨u,hu.le⟩ y := by
  intro J S
  let H := crosses (line B a) z u
  let F := {ω | z - line B a ω u ∈ J}
  have hc : ∀ᵐ ω ∂μ, ContinuousAt (balance a J) (line B a ω u-z) := by
    filter_upwards [atomless h hu a (2*z), atomless h hu a (2*z+1),
      atomless h hu a 0, atomless h hu a (-1)] with ω h₁ h₂ h₃ h₄
    refine continuous_balance _ (interval_cont continuousAt_id rfl ?_ ?_)
      (interval_cont continuousAt_neg rfl ?_ ?_)
    · exact fun he => h₁ (by linarith)
    · exact fun he => h₂ (by linarith)
    · exact fun he => h₃ (by linarith)
    · exact fun he => h₄ (by linarith)
  have hm : MeasurableSet H := crosses_measurable hu.le (fun w _ => line_meas h a w)
    (fun ω _ _ => (line_cont h a ω).continuousWithinAt)
  have hp := reflect_integral h (J := J) measurableSet_Ioc
    (fun _ hw => hz.trans hw.1) hu hz hc
  have hl : HasLaw (fun ω => z - line B a ω u) (gaussianReal (a*u+z) ⟨u,hu.le⟩) μ := by
    have h' := gaussianReal_add_const (gaussianReal_neg (line_law h hu.le a)) z
    rw [neg_neg] at h'
    simp_rw [sub_eq_neg_add]
    exact h'
  have hf : μ.real F = (gaussianReal (a*u+z) ⟨u,hu.le⟩).real J := by
    rw [← hl.map_eq, map_measureReal_apply
      (show Measurable (fun ω => z - line B a ω u) from measurable_const.sub
        (line_meas h _ _)) measurableSet_Ioc]
    rfl
  have he : μ.real (H ∩ F) + μ.real S = μ.real F := by
    rw [Set.inter_comm]
    exact measureReal_inter_add_sdiff hm
  rw [hf, hp] at he
  unfold J at he
  rw [shift_strip _ _ ⟨u,hu.le⟩, shift_strip _ _ ⟨u,hu.le⟩, add_sub_cancel_right, show a*u-z-z = a*u-2*z by ring,
    density_integral _ hu, density_integral _ hu] at he
  rw [integral_sub (integrable_gaussianPDFReal _ ⟨u,hu.le⟩).integrableOn
    ((integrable_gaussianPDFReal _ ⟨u,hu.le⟩).const_mul _).integrableOn, integral_const_mul]
  linarith

private theorem tilt_exp (m u y r : ℝ) (hu : 0 < u) :
    Real.exp (m*r) * Real.exp (-((y - (-m*u-r))^2)/(2*u)) =
      Real.exp (-(m*y+m^2*u/2)) * Real.exp (-((y+r)^2)/(2*u)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem strip_lower (m s : ℝ) (hm : 0 ≤ m) (hs : 0 < s) (hu : 0 < u)
    {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    Real.exp (-(m + m^2*u/2)) * ((Real.sqrt (2*Real.pi))⁻¹ / Real.sqrt u *
      (Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u)))) ≤
    gaussianPDFReal (-m*u) ⟨u,hu.le⟩ y -
      Real.exp (-(2*(-m)*(s/2))) * gaussianPDFReal (-m*u-2*(s/2)) ⟨u,hu.le⟩ y := by
  have hp : 0 ≤ Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u)) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by nlinarith [hy.1]) (by positivity))
  apply le_trans (b := Real.exp (-(m*y + m^2*u/2)) * ((Real.sqrt (2*Real.pi))⁻¹ /
    Real.sqrt u * (Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u)))))
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith [hy.2])) (mul_nonneg (by positivity) hp)
  have he := tilt_exp m u y 0 hu
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, add_zero] at he
  have hd : (Real.sqrt (2*Real.pi*u))⁻¹ =
      (Real.sqrt (2*Real.pi))⁻¹ / Real.sqrt u := by
    rw [Real.sqrt_mul (by positivity), mul_inv, div_eq_mul_inv]
  apply le_of_eq
  change _ = gaussianPDFReal (-m*u) (NNReal.mk u hu.le) y - Real.exp (-(2*(-m)*(s/2))) *
    gaussianPDFReal (-m*u-2*(s/2)) (NNReal.mk u hu.le) y
  simp only [gaussianPDFReal, NNReal.coe_mk, hd, he, show 2*(s/2) = s by ring, show -(2*(-m)*(s/2)) = m*s by ring]
  rw [mul_left_comm (Real.exp (m*s)), tilt_exp m u y s hu]
  ring

theorem survival [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {s : ℝ} (hs : 0 < s) (t : ℝ) (hu : 0 < u) :
    survivalTest s t u ≤ 1 - μ.real {ω | s ≤ peak (basePath B t) u ω} := by
  let m := u+|t|
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : Measurable (peak (basePath B t) u) := by
    apply measurable_peak hu.le (fun ω => bounded_base h ω t u)
    · intro w _
      unfold basePath
      have := h.measurableB
      fun_prop
    · intro ω _ _
      unfold basePath
      have := h.continuousB ω
      fun_prop
  rw [← probReal_univ (μ := μ), ← measureReal_compl (measurableSet_le measurable_const hm')]
  let F := {ω | s/2 - line B (-m) ω u ∈ Set.Ioc (s/2) (s/2+1)}
  have hf : μ.real (F \ crosses (line B (-m)) (s/2) u) ≤
      μ.real {ω | s ≤ peak (basePath B t) u ω}ᶜ := by
    refine measureReal_mono ?_
    intro ω hω
    have he : peak (basePath B t) u ω ≤ s/2 := by
      refine csSup_le ((Set.nonempty_Icc.mpr hu.le).image _) ?_
      rintro _ ⟨w,hw,rfl⟩
      have hg : line B (-m) ω w ≤ s/2 := le_of_not_gt (fun h' => hω.2 ⟨w,hw,h'⟩)
      unfold basePath
      unfold line m at hg
      nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2),
        mul_le_mul_of_nonneg_right (neg_le_abs t) hw.1]
    exact not_le.mpr (he.trans_lt (by linarith))
  refine le_trans ?_ hf
  rw [strip_identity h hu (half_pos hs) (-m), survivalTest, reflectedStrip,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc
    (fun y hy => strip_lower m s hm hs hu hy)
  · apply ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
    fun_prop
  · exact (integrable_gaussianPDFReal _ ⟨u,hu.le⟩).integrableOn.sub
      ((integrable_gaussianPDFReal _ ⟨u,hu.le⟩).const_mul _).integrableOn

end Wiener
end Entrance
