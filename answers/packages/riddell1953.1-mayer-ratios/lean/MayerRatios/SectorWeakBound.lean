module

public import MayerRatios.SectorWeakTransform

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Peaks

variable {h : ℝ}

lemma at_zero (σ : Laws) (h X : ℝ) : 0 ≤ (error σ h X 0).re := by
  have he (t : Interval) : integrand (X:ℂ) t = (Real.exp (t.val * -X) : ℂ) := by
    rw [integrand,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [error,add_zero,Complex.div_ofReal_re,kernel_law]
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  exact div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (scale_pos _ _).le

lemma limit_bound (hh : 0 < h) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Barrier.Over.D h w / 2‖ ≤ 1 := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2),Barrier.Over.D]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp]
  have h₁ : (-w).re ≤ 0 := by simpa using hw
  have h₂ : (-(1+(h:ℂ))*w).re ≤ 0 := by
    simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.add_re,
      Complex.ofReal_re,Complex.one_re,Complex.add_im,Complex.one_im,Complex.ofReal_im,
      add_zero,zero_mul,sub_zero]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) hw)
  exact (add_le_add (Real.exp_le_one_iff.mpr h₁) (Real.exp_le_one_iff.mpr h₂)).trans
    (by norm_num)

lemma ratio {x a D : ℂ} {d : ℝ} (hp : 0 ≤ a.re) (hx : ‖x‖ ≤ d) (ha : ‖a‖ ≤ d)
    (hD : ‖D/2‖ ≤ 1) : ‖(x+D)/(a+2) - D/2‖ ≤ d := by
  have hl : 2 ≤ ‖a+2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hp]
  have hn : 0 < ‖a+2‖ := (by norm_num : (0:ℝ) < 2).trans_le hl
  rw [div_sub' (norm_pos_iff.mp hn),show x+D-(a+2)*(D/2) = x-a*(D/2) by ring,
    norm_div,div_le_iff₀ hn]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ d + d := add_le_add hx ((mul_le_of_le_one_right (norm_nonneg _) hD).trans ha)
    _ = d * 2 := (mul_two d).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl ((norm_nonneg _).trans ha)

end Peaks

end
end MayerRatios.Sector
