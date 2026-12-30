module

public import MayerRatios.CutDefs

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

private lemma stripPhase (κ : Fluid) (hy : 0 < s.im) (hp : s.im < Real.pi) :
    ∃ L : ℂ, activity κ s = -Complex.exp L ∧
      L.im = Curve.angle 1 κ.τ (-s.re) s.im ∧ -Real.pi < L.im ∧ L.im < 2 * Real.pi := by
  let w := Curve.pt (-s.re) s.im
  have hw : w = -conj s := by apply Complex.ext <;> simp [w]
  have hwim : w.im = s.im := Curve.pt_im _ _
  have hpos : 0 < w.im := hwim.symm ▸ hy
  have hstrip : w.im ∈ Set.Ico 0 (Real.pi / 1) := by
    rw [hwim, div_one]
    exact ⟨hy.le, hp⟩
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (Curve.on_slit hpos)
  let L := -conj (Curve.LogQ 1 κ.τ w)
  have hangle : L.im = Curve.angle 1 κ.τ (-s.re) s.im := by
    simp only [L, Complex.neg_im, Complex.conj_im, neg_neg]
    rfl
  refine ⟨L, ?_, hangle, ?_⟩
  · have hF : F κ.τ w = conj (κ.β s) := by
      rw [Concave.reflect, κ.numerator, hw]
    dsimp only [L]
    rw [activity, Complex.exp_neg, Complex.exp_conj, Curve.exp_LogQ κ.law hstrip hw0,
      hF, map_div₀, inv_div, hw]
    simp [neg_div]
  · rw [hangle, Curve.angle_eq]
    obtain ⟨hlo,hhi⟩ := Curve.logF_bounds κ.law hstrip
    have ha := Complex.arg_nonneg_iff.mpr hpos.le
    have hb := Complex.arg_le_pi w
    change -Real.pi < (Curve.logF 1 κ.τ w).im - w.arg ∧
      (Curve.logF 1 κ.τ w).im - w.arg < 2 * Real.pi
    constructor <;> linarith

private lemma exp_real_phase {L : ℂ} {x : ℝ} (hlo : -Real.pi < L.im)
    (hhi : L.im < 2 * Real.pi) (hx : 0 < x) (he : Complex.exp L = x) : L.im = 0 := by
  have h : Complex.exp L = Complex.exp (Real.log x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hx, he]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hu : L.im = (n : ℝ) * (2 * Real.pi) := by
    rw [hn]
    simp
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · simp [hu, hn]
  · have hge : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.pi_pos]

/-- At a negative real activity the strip selects a point of the boundary curve. -/
theorem negative (hc : CurveData κ u) (hy : 0 < s.im) (hp : s.im < Real.pi) :
    (∃ x : ℝ, x < 0 ∧ κ.H x s = 0) ↔ -s.re = u s.im := by
  obtain ⟨L, he, ha, hlo, hhi⟩ := stripPhase κ hy hp
  have hm := Curve.angle_mono κ.law (derivative_threshold κ.law)
    (y := s.im) ⟨hy, by rwa [div_one]⟩
  have hc' := hc.phase s.im ⟨hy.le, hp⟩
  constructor
  · rintro ⟨x, hx, hs⟩
    have hx' : Complex.exp L = ((-x : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, ← activity_eq hs, he, neg_neg]
    have hzero := exp_real_phase hlo hhi (neg_pos.mpr hx) hx'
    exact hm.injective (ha.symm.trans (hzero.trans hc'.symm))
  · intro hs
    have hzero : L.im = 0 := by rw [ha, hs, hc']
    have hβ : κ.β s ≠ 0 := by
      intro hz
      simp [activity, hz, Complex.exp_ne_zero] at he
    refine ⟨-Real.exp L.re, neg_lt_zero.mpr (Real.exp_pos _), ?_⟩
    have hx : ((-Real.exp L.re : ℝ) : ℂ) = activity κ s := by
      rw [Complex.ofReal_neg, Complex.ofReal_exp, he, show (L.re : ℂ) = L from
        Complex.ext rfl hzero.symm]
    rw [hx]
    exact H_activity hβ

/-- A point to the right of the curve in the upper strip has activity in the upper half-plane. -/
theorem imageUpper (hc : CurveData κ u) (hs : s ∈ imageSide u) :
    0 < (activity κ s).im := by
  obtain ⟨L, he, ha, hlo, _⟩ := stripPhase κ hs.1 hs.2.1
  have hm := Curve.angle_mono κ.law (derivative_threshold κ.law)
    (y := s.im) ⟨hs.1, by rw [div_one]; exact hs.2.1⟩
  have hneg : L.im < 0 := by
    rw [ha, ← hc.phase s.im ⟨hs.1.le, hs.2.1⟩]
    exact hm hs.2.2
  rw [he, Complex.neg_im, Complex.exp_im]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _)
    (Real.sin_neg_of_neg_of_neg_pi_lt hneg hlo))

end
end MayerRatios.Cut
