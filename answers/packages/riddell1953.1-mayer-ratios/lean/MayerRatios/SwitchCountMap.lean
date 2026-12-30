module

public import MayerRatios.SwitchDefs
public import MayerRatios.BarrierRate
public import MayerRatios.BarrierPersistence

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

namespace Counting

open Metric

variable {P : ℂ → ℂ} {s t : ℂ} {κ : Fluid} {D L : ℝ}

def chart (s t w : ℂ) := s + (t-s)*w

def window (s t : ℂ) := chart s t '' closedBall 0 2

def scaled (G : ℂ → ℂ) (s t w : ℂ) := G (chart s t w) / G s

def profile (P : ℂ → ℂ) (s t w : ℂ) := P (chart s t w) - P s

@[simp] lemma chart_zero (s t : ℂ) : chart s t 0 = s := by simp [chart]

@[simp] lemma chart_one (s t : ℂ) : chart s t 1 = t := by simp [chart]

lemma chart_cont (s t : ℂ) : Continuous (chart s t) := by
  unfold chart
  fun_prop

lemma profile_analytic (ha : AnalyticOnNhd ℂ P upper)
    (hd : ∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper) :
    AnalyticOnNhd ℂ (profile P s t) (ball 0 2) := by
  intro w hw
  have hh : AnalyticAt ℂ (chart s t) w := by unfold chart; fun_prop
  have hh' : chart s t w ∈ upper := hd w (mem_ball_zero_iff.mp hw).le
  exact ((ha _ hh').comp hh).sub analyticAt_const

lemma transfer {G : ℂ → ℂ} (h : t-s ≠ 0) (hn : G s ≠ 0)
    (R : Removal (scaled G s t) 2 D) {a : ℝ} (hk : a ≤ R.k) :
    zerosAtLeast G (window s t) a := by
  let inv := fun z => (z-s)/(t-s)
  let H := fun z => G s * R.G (inv z) * ∏ i, (R.w i / (t-s))
  have hH : Differentiable ℂ H := by
    have hg := R.regular
    unfold H inv
    fun_prop
  refine ⟨R.k,hk,fun i => chart s t (-(R.w i)⁻¹),fun i =>
    ⟨_,mem_closedBall_zero_iff.mpr (R.roots i).2,rfl⟩,H,hH,?_⟩
  intro z
  have he := R.eqn (inv z)
  have hz : chart s t (inv z) = z := by unfold chart inv; field_simp; ring
  rw [scaled,hz] at he
  have hr (i : Fin R.k) :
      R.w i / (t-s) * (z - chart s t (-(R.w i)⁻¹)) = 1 + R.w i * inv z := by
    have hi := (R.roots i).1
    unfold chart inv
    field_simp
    ring
  unfold H
  rw [mul_assoc,← prod_mul_distrib]
  simp only [hr]
  rw [mul_assoc,← he]
  field_simp

lemma extract (hf : Repulsive κ.f) (hL : 0 < L) (hn : κ.Z L s ≠ 0)
    (hl : -D < Real.log ‖κ.Z L s‖ / L) :
    Nonempty (Removal (scaled (κ.Z L) s t) 2 ((‖s‖+‖t-s‖*6+D)*L)) := by
  obtain ⟨hd,_,hb⟩ := Zeros.entire_region (D := Jacobi.sectionBox L) hf measurableSet_Icc
    (Jacobi.finite_box L)
  rw [Interval.section_volume,max_eq_left hL.le] at hb
  have hlow : Real.exp (-D * L) ≤ ‖κ.Z L s‖ := by
    refine (Real.exp_le_exp.mpr ((lt_div_iff₀ hL).mp hl).le).trans ?_
    rw [Real.exp_log (norm_pos_iff.mpr hn)]
  apply remove (by norm_num : (0:ℝ) < 2)
  · exact (hd.comp (show Differentiable ℂ (chart s t) by unfold chart; fun_prop)).div_const _
  · simp [scaled,hn]
  intro w hw
  rw [scaled,norm_div]
  refine (div_le_div₀ (Real.exp_pos _).le (hb _) (Real.exp_pos _) hlow).trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp]
  have hw' : ‖chart s t w‖ ≤ ‖s‖ + ‖t-s‖*6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by norm_num at hw; exact hw) (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hw' hL.le]

end Counting

end
end MayerRatios.Switch
