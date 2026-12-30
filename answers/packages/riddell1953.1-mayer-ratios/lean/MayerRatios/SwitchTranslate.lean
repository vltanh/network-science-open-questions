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
theorem atBoundary (hp : 0 < p) (hp' : p ≤ 1) (hy : 0 < s.im)
    (hπ : s.im < Real.pi) (ht : 0 ≤ T s) (hj : J p s = 0) :
    admissible s.im (T s) ∧ s.re = abscissa s.im (T s) ∧ ratio p = odds s.im (T s) := by
  have ha := sinc_gt hy hπ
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

end
end MayerRatios.Switch
