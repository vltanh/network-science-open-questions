module

public import MayerRatios.SwitchPhase
public import MayerRatios.SwitchTranslateScale
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- Parameters of a nonreal boundary point. -/
theorem atBoundary (hp : 0 < p) (hp' : p ≤ 1) (hs : s ∈ region p)
    (hy : 0 < s.im) (hj : J p s = 0) :
    admissible s.im (T s) ∧ s.re = abscissa s.im (T s) ∧ ratio p = odds s.im (T s) := by
  have ha := sinc_gt hy (strip hp hp' hs).1
  have ht := hs.2.2.1
  have hq : q p s.re * (1+2*T s*c s.im) = T s := by
    unfold J at hj
    linarith only [hj]
  have hb : admissible s.im (T s) := by
    refine ⟨ht,?_⟩
    rcases ht.eq_or_lt with h | h
    · simp [← h]
    exact pos_of_mul_pos_right (hq.trans_gt h) (Phase.qpos hp hp' s.re)
  have hx : s.re = abscissa s.im (T s) := by
    rw [abscissa,eq_div_iff ha.ne',T]
    ring
  refine ⟨hb,hx,(Boundary.ratio_iff hb).mpr ?_⟩
  rw [← hx,hq]

/-- The activity and the translated characteristic function at a boundary point. -/
theorem translated (hp : 0 < p) (hp' : p ≤ 1) (hy : 0 < y) (hπ : y < Real.pi)
    (hb : admissible y b) (he : ratio p = odds y b) :
    let x := abscissa y b
    let z := g p ((x:ℂ) + y*Complex.I)
    z = -((1+2*b*c y)*Real.exp x/(Real.sinc y*p) : ℝ) ∧
      ∀ w, Real.sinc y * H 1 p z (x+w) = W y b w := by
  intro x z
  let z₀ : ℂ := -((1+2*b*c y)*Real.exp x/(Real.sinc y*p) : ℝ)
  have ha := sinc_gt hy hπ
  have hu (w : ℂ) : (Real.sinc y:ℂ) * H 1 p z₀ (x+w) = W y b w := by
    simpa only [Complex.ofReal_neg] using Boundary.shift hp ha hb he w
  have hr : W y b ((y:ℂ)*Complex.I) = 0 :=
    (stationary hy hπ hb (by simp) (by simp [abs_of_pos hy])).1 b
  have hh : H 1 p z₀ ((x:ℂ)+y*Complex.I) = 0 :=
    (mul_eq_zero.mp ((hu _).trans hr)).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')
  have hn : B 1 p ((x:ℂ)+y*Complex.I) ≠ 0 :=
    (phaseJ hp hp' (by simpa using hy.le) (by simpa using hπ)).1
  have hz : z = z₀ := (div_eq_iff hn).mpr (sub_eq_zero.mp hh)
  refine ⟨hz,?_⟩
  rw [hz]
  exact hu

namespace Boundary

lemma below (hy : 0 < y) (hπ : y < Real.pi) (hc : 0 < c y) (hb : 0 < b)
    (he : ratio p = odds y b) {v : ℝ} (hv : 0 < v) (hv' : v < y) :
    0 < J p ((abscissa y b : ℂ) + v*Complex.I) := by
  let x := abscissa y b
  have ha := sinc_gt hy hπ
  have hx : 0 < x := div_pos (add_pos hc hb) ha
  have ht : admissible y b := ⟨hb.le,by positivity⟩
  have hq : q p x * (1+2*b*c y) = b := (ratio_iff ht).mp he
  have hq' : 0 < q p x := pos_of_mul_pos_left (hq.trans_gt hb) ht.2.le
  have h₁ : (1-2*c y*q p x)*b = q p x := by linarith only [hq]
  have h₂ := pos_of_mul_pos_left (h₁.trans_gt hq') hb.le
  have hl : c v < c y := neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi hv.le hπ.le hv')
  have hg : 1-2*c y*q p x < 1-2*c v*q p x := by
    linarith only [mul_lt_mul_of_pos_right hl hq']
  have hr : b < Real.sinc v*x-c v := by
    have hs := mul_lt_mul_of_pos_right ((sincSlope hy hπ).2 v hv.le hv') hx
    have hp : Real.sinc y*x = c y+b := position ha
    linarith only [hl,hs,hp]
  simp only [J,T,Complex.add_im,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,zero_add,
    Complex.add_re,Complex.mul_I_re,neg_zero,add_zero]
  exact sub_pos.mpr (h₁.symm.trans_lt (mul_lt_mul hg hr.le hb (h₂.trans hg).le))

end Boundary

/-- The vertical segment below a crossing maps to the upper half-plane. -/
theorem vertical (hp : 0 < p) (hp' : p ≤ 1) (hy : 0 < y) (hπ : y < Real.pi)
    (hc : 0 < c y) (hb : 0 < b) (he : ratio p = odds y b)
    {v : ℝ} (hv : 0 < v) (hv' : v < y) :
    0 < (g p ((abscissa y b : ℂ) + v*Complex.I)).im := by
  let s := (abscissa y b : ℂ) + v*Complex.I
  have hs : 0 < s.im := by simpa [s] using hv
  have ht : s.im < Real.pi := by simpa [s] using hv'.trans hπ
  have hd := norm_pos_iff.mpr (Phase.R_ne hp hp' hs.le ht)
  have hj := Boundary.below hy hπ hc hb he hv hv'
  rw [(phaseJ hp hp' hs.le ht).2.2]
  exact div_pos (mul_pos (mul_pos (Real.exp_pos _) hs) hj) (mul_pos hp (pow_pos hd _))

end
end MayerRatios.Switch
