module

public import MayerRatios.BarrierDensity
public import MayerRatios.SectorPress

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric Threshold

variable {τ : Measure ℝ} {ε M X a r : ℝ} {z w ξ : ℂ}

open Barrier

lemma baseActivity (ht : Thresholds 1 τ) (hx : 0 < X) :
    ∃ a : ℝ, X ≤ a ∧ (X:ℂ) = a * kernel τ X := by
  let κ := Fluid.ofLaw ht
  have hm := κ.major_pos X
  have he : κ.major X ≤ 1 := by
    have hu := κ.major_anti hx.le
    simpa [Fluid.major] using hu
  refine ⟨X / κ.major X,(le_div_iff₀ hm).mpr (mul_le_of_le_one_right hx.le he),?_⟩
  change (X:ℂ) = _ * κ.β X
  rw [κ.real_value,← Complex.ofReal_mul,div_mul_cancel₀ _ hm.ne']

lemma axis_root (hx : 0 < X) (he : (X:ℂ) = a * kernel τ X)
    (hu : tilt τ X w ≠ 0) (hz : ξ = (1 + w / X) / tilt τ X w) :
    (X:ℂ) + w = (a:ℂ) * ξ * kernel τ (X+w) := by
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have ht := ((div_eq_iff hu).mp hz.symm).symm
  rw [tilt,← mul_div_assoc] at ht
  have hn : kernel τ X ≠ 0 := right_ne_zero_of_mul (he ▸ hx' : (a:ℂ) * kernel τ X ≠ 0)
  rw [div_eq_iff hn] at ht
  rw [mul_assoc,ht,mul_left_comm,← he]
  field_simp

lemma near_root (hx : 0 < X) (he : (X:ℂ) = a * kernel τ X)
    (hz : (X:ℂ) + w = (a:ℂ) * ξ * kernel τ (X+w)) :
    1 + w / X = ξ * tilt τ X w := by
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn : kernel τ X ≠ 0 := right_ne_zero_of_mul (he ▸ hx' : (a:ℂ) * kernel τ X ≠ 0)
  rw [tilt,← mul_div_assoc,eq_div_iff hn]
  apply mul_left_cancel₀ (show (a:ℂ) ≠ 0 from left_ne_zero_of_mul (he ▸ hx'))
  rw [mul_left_comm,← he,← mul_assoc,← hz]
  field_simp

lemma move_bound (ha : 0 < a) (hr : 0 < r) (hh : r < 1/2)
    (hz : ‖z-(a:ℂ)‖ < a*r) :
    0 < z.re ∧ ‖z-(a:ℂ)‖ / min a z.re < 2*r := by
  have hu := (z-(a:ℂ)).abs_re_le_norm.trans_lt hz
  rw [Complex.sub_re,Complex.ofReal_re] at hu
  have h₀ : a/2 < z.re := by nlinarith [(abs_lt.mp hu).1]
  have hl : a/2 < min a z.re := lt_min (by linarith) h₀
  refine ⟨(half_pos ha).trans h₀,(div_lt_iff₀ ((half_pos ha).trans hl)).mpr ?_⟩
  linarith only [hz,mul_lt_mul_of_pos_left hl hr]

lemma fromTest (ht : Thresholds 1 τ) (he : 0 < ε) (hm : 0 < M) (hc : Test τ ε M) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
        zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) K (c*L) := by
  obtain ⟨X,v,r,hx,hr,hr',hrε,hu,hc⟩ := hc
  have hX : 0 < X := by linarith only [hm,hx]
  let ξ := (1 + axis v / X) / tilt τ X (axis v)
  have hξ : ‖ξ-1‖ < r := hc.1
  obtain ⟨a,hax,ha⟩ := baseActivity ht hX
  have h₀ := hX.trans_le hax
  let z := (a:ℂ) * ξ
  have hz : ‖z - (a:ℂ)‖ < a*r := by
    rw [show z - (a:ℂ) = (a:ℂ)*(ξ-1) by ring,norm_mul,Complex.norm_of_nonneg h₀.le]
    exact mul_lt_mul_of_pos_left hξ h₀
  obtain ⟨P,hA,hP,hi,hmv⟩ := pressureDisk ht
  have hpa : P a = X := by
    have hr₀ := (hP a h₀).2
    have hreal : P a = ((P a).re:ℂ) := Complex.ext rfl (hi a h₀)
    rw [hreal] at hr₀
    exact hreal.trans (congrArg Complex.ofReal (unique_real ht h₀ hr₀ ha))
  have ⟨hz',hd⟩ := move_bound h₀ hr hr' hz
  have hd' := (hmv _ _ h₀ hz').trans_lt hd
  rw [hpa] at hd'
  have hlt : (P z).re < ((X:ℂ) + axis v).re := by
    rw [Complex.add_re,show (axis v).re = 0 by simp [axis], add_zero,Complex.ofReal_re]
    by_contra! hge
    refine hc.2 (P z - X) (by simpa using sub_nonneg.mpr hge) hd'.le (near_root hX ha ?_)
    rw [add_sub_cancel]
    exact (hP _ hz').2
  have hsize : M < a-a*r := by nlinarith only [hx,hax,mul_lt_mul_of_pos_left hr' h₀]
  have hin : a*r < a := by linarith only [hsize,hm]
  have hs : a*r < ε * (a - a*r) := by linarith only [mul_lt_mul_of_pos_left hrε h₀]
  refine competitorZeros (κ := Fluid.ofLaw ht) he hin hs hsize ?_ (P := P) ?_
    (z := z) (s := (X:ℂ) + axis v) (mem_ball.mpr (by rwa [dist_eq_norm])) (sub_eq_zero.mpr (axis_root hX ha hu rfl)) hlt
  · intro b hb
    have hb' := disk_pos hin hb
    exact ⟨hi _ hb',(hP _ hb').1,sub_eq_zero.mpr (hP _ hb').2⟩
  exact fun w hw => hA w (move_bound (z := w) h₀ hr hr' (by simpa only [mem_ball,dist_eq_norm] using hw)).1

end
end MayerRatios.Sector
