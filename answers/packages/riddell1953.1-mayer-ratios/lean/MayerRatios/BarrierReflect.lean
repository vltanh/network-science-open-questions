module

public import MayerRatios.BarrierDefs
public import MayerRatios.ZerosLog
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

/-- Real part on a conjugate pair of points, with pressure normalization. -/
def symmetricLog (G : ℂ → ℂ) (L : ℝ) (z : ℂ) :=
  (Real.log ‖G z‖ + Real.log ‖G (conj z)‖) / (2*L)

lemma reflected {G : ℂ → ℂ} {C L r s : ℝ} (hL : 0 < L) (hc : 0 < C)
    (hs : 0 < s) (hsr : s < r) (hG : Differentiable ℂ G) (he : G 0 = 1)
    (hb : ∀ z, ‖z‖ < r → G z ≠ 0 ∧ ‖G z‖ ≤ Real.exp (C*L)) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 s) ∧
      (∀ z, ‖z‖ < s → ‖A z‖ ≤ 2*C*s/(r-s)) ∧
      (∀ z, ‖z‖ < s → (A z).re = symmetricLog G L z) ∧
      ∀ x : ℝ, (A x).im = 0 := by
  have hr := hs.trans hsr
  obtain ⟨g,hg,hg₀,hg'⟩ := Zeros.log_ball hG he hr (fun z hz => (hb z (mem_ball_zero_iff.mp hz)).1)
  have hm : Set.MapsTo g (ball 0 r) {z : ℂ | z.re ≤ C*L} := by
    intro z hz
    have ha := (hb z (mem_ball_zero_iff.mp hz)).2
    rwa [hg' z hz,Complex.norm_exp,Real.exp_le_exp] at ha
  have hnorm (z : ℂ) (hz : ‖z‖ < s) : ‖g z‖ ≤ 2*C*s/(r-s)*L := by
    have ha := Complex.borelCaratheodory_zero (mul_pos hc hL) hg hm hr
      (mem_ball_zero_iff.mpr (hz.trans hsr)) hg₀
    refine ha.trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ (sub_pos.mpr hsr) (sub_le_sub_left hz.le r)
    nlinarith only [mul_le_mul_of_nonneg_left hz.le (show 0 ≤ 2 * C * L by positivity)]
  let A := fun z : ℂ => (g z + conj (g (conj z))) / ((2*L:ℝ):ℂ)
  refine ⟨A,?_,?_,?_,?_⟩
  · intro z hz
    have hu := (mem_ball_zero_iff.mp hz).trans hsr
    have ha := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
    have ha' := hg.differentiableAt (isOpen_ball.mem_nhds
      (show conj z ∈ ball 0 r by simpa [mem_ball] using hu))
    exact ((ha.add (differentiableAt_conj_conj_iff.mpr ha')).div_const _).differentiableWithinAt
  · intro z hz
    unfold A
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]
    exact (add_le_add (hnorm z hz) (hnorm (conj z) (by simpa using hz))).trans_eq (by ring)
  · intro z hz
    have ht := hz.trans hsr
    unfold A symmetricLog
    rw [Complex.div_ofReal_re,Complex.add_re,Complex.conj_re,
      hg' z (mem_ball_zero_iff.mpr ht),hg' (conj z) (by simpa [mem_ball] using ht),
      Complex.norm_exp,Complex.norm_exp,Real.log_exp,Real.log_exp]
  · intro x
    unfold A
    rw [Complex.div_ofReal_im]
    simp

end
end MayerRatios.Barrier
