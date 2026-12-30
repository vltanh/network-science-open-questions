module

public import MayerRatios.BarrierStrip
public import MayerRatios.BarrierLap
public import MayerRatios.ZerosGas

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

variable {h p r a R b : ℝ} {P : ℂ → ℂ} {z : ℂ}

def rate (h p : ℝ) (z : ℂ) (L : ℝ) := Real.log ‖Z h p L z‖ / L

lemma simple_rate (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P)
    (hr : 0 < R) (hz : ∀ᶠ L : ℝ in atTop, Z h p L z ≠ 0)
    (ht : Tendsto (rate h p z) atTop (𝓝 b)) :
    Tendsto (fun L => Real.log ‖centred (Z h p L) a (z-a)‖ / L)
      atTop (𝓝 (b - (P a).re)) := by
  obtain ⟨h₁,δ,hd,h₂⟩ := diameter hh hw hp hp' hl ha hP (mem_ball_self hr)
  refine (ht.sub h₁).congr' ?_
  filter_upwards [hz,h₂] with L hn hL
  have hn' := hL _ (mem_ball_self hd)
  simp only [rate,centred,add_sub_cancel,norm_div,Real.log_div
    (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hn'),sub_div]

def reference (P : ℂ → ℂ) (a : ℝ) (w : ℂ) := P (a+w) - P a

lemma reference_analytic (hr : r < R) (hA : AnalyticOnNhd ℂ P (ball (a:ℂ) R)) :
    AnalyticOnNhd ℂ (reference P a) (ball 0 r) := by
  intro w hw
  have ht : (a:ℂ) + w ∈ ball (a:ℂ) R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact lt_trans (mem_ball_zero_iff.mp hw) hr
  exact ((hA _ ht).comp (f := fun z : ℂ => (a:ℂ)+z) (analyticAt_const.add analyticAt_id)).sub
    analyticAt_const

lemma diameter_rate (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P) (hr : r < R)
    (x : ℝ) (hx : |x| < r) :
    (reference P a x).im = 0 ∧
    Tendsto (fun L => Real.log ‖centred (Z h p L) a x‖ / L)
      atTop (𝓝 (reference P a x).re) := by
  have hr' := (abs_nonneg x).trans_lt (hx.trans hr)
  have h : (↑(a+x):ℂ) ∈ ball (a:ℂ) R := by
    rw [Complex.ofReal_add,mem_ball,dist_eq_norm,add_sub_cancel_left,
      Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans hr
  obtain ⟨ht,δ,hd,hb⟩ := diameter hh hw hp hp' hl ha hP h
  unfold reference
  rw [← Complex.ofReal_add,Complex.sub_im,Complex.sub_re,(hP _ h).1,
    (hP a (mem_ball_self hr')).1,sub_zero]
  refine ⟨rfl,?_⟩
  have he := simple_rate (z := ((a+x:ℝ):ℂ)) hh hw hp hp' hl ha hP hr'
    (hb.mono fun _ hu => hu _ (mem_ball_self hd)) ht
  rw [Complex.ofReal_add,add_sub_cancel_left] at he
  rw [Complex.ofReal_add]
  exact he

lemma removable (hf : Repulsive (barrier h p)) (hr : 0 < r) (ha : 0 < a)
    {L : ℝ} (hL : 0 < L) (hm : 1 ≤ ‖Z h p L a‖) :
    Nonempty (Removal (centred (Z h p L) a) r ((a+3*r)*L)) := by
  have hn : Z h p L a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨hd,_,hb⟩ := Zeros.entire_region (D := Jacobi.sectionBox L) hf measurableSet_Icc
    (Jacobi.finite_box L)
  rw [Interval.section_volume,max_eq_left hL.le] at hb
  apply remove hr
  · exact (hd.comp (differentiable_const (a:ℂ) |>.add differentiable_id)).div_const _
  · simp [centred,hn]
  intro z hz
  rw [centred,norm_div]
  refine (div_le_self (norm_nonneg _) hm).trans ((hb _).trans (Real.exp_le_exp.mpr ?_))
  rw [mul_comm (a+3*r)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hL.le
  rw [Complex.norm_of_nonneg ha.le]
  exact add_le_add le_rfl hz

lemma size_centre (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P)
    (hr : 0 < R) : ∀ᶠ L : ℝ in atTop, 1 ≤ ‖Z h p L a‖ := by
  have hx : (a:ℂ) ∈ ball (a:ℂ) R := mem_ball_self hr
  have ht := (diameter hh hw hp hp' hl ha hP hx).1
  filter_upwards [ht.eventually (lt_mem_nhds (hP _ hx).2.1),eventually_gt_atTop 0]
    with L hL h₀
  by_contra! hn
  have he := Real.log_nonpos (norm_nonneg _) hn.le
  exact hL.not_ge (div_nonpos_of_nonpos_of_nonneg he h₀.le)

end
end MayerRatios.Barrier
