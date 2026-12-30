module

public import MayerRatios.BarrierAngle
public import MayerRatios.BarrierPositive

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold
open scoped ComplexConjugate
variable {h p r : ℝ} {z s t : ℂ} {P : ℂ → ℂ}

lemma real_no_tie {κ : Fluid}
    (hs : κ.H z s = 0) (ht : κ.H z t = 0)
    (hi : s.im = 0) (he : t.re = s.re) : t = s := by
  have ha : ‖t‖ ≤ ‖s‖ := calc
    ‖t‖ = ‖z‖ * ‖κ.β t‖ := (congrArg norm (sub_eq_zero.mp ht)).trans (norm_mul _ _)
    _ ≤ ‖z‖ * κ.major t.re := mul_le_mul_of_nonneg_left (κ.norm t) (norm_nonneg _)
    _ = ‖z‖ * ‖κ.β s‖ := by
      have h' : s = (s.re:ℂ) := Complex.ext rfl hi
      rw [he,show κ.β s = _ from (congrArg κ.β h').trans (κ.real_value s.re),
        Complex.norm_of_nonneg (κ.major_pos _).le]
    _ = ‖s‖ := ((congrArg norm (sub_eq_zero.mp hs)).trans (norm_mul _ _)).symm
  have h' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hi,he] at h'
  apply Complex.ext he
  rw [hi]
  nlinarith

lemma root_conj (hs : H h p z s = 0) : H h p (conj z) (conj s) = 0 := by
  simpa [H,B,← Complex.exp_conj] using congrArg (fun w : ℂ => conj w) hs

lemma cut_conj (hz : z ∈ cut r) : conj z ∈ cut r := by
  simpa [cut] using hz

lemma branch_conj (hr : 0 < r) (ha : AnalyticOnNhd ℂ P (cut r))
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re)
    (hz : z ∈ cut r) : conj (P z) = P (conj z) := by
  have hh : AnalyticOnNhd ℂ (conj ∘ P ∘ conj) (cut r) := by
    apply DifferentiableOn.analyticOnNhd _ (open_cut _)
    intro u hu
    exact (differentiableAt_conj_conj_iff.mpr (ha _ (cut_conj hu)).differentiableAt).differentiableWithinAt
  have he : Set.EqOn (conj ∘ P ∘ conj) P (cut r) := by
    refine agree (cut_preconnected hr) (cut_zero hr) hh ha ?_
    filter_upwards [self_mem_nhdsWithin] with x hx'
    simpa using Complex.conj_eq_iff_im.mpr (hx x hx').1
  simpa using he (cut_conj hz)

lemma branch_no_tie (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ P (cut r))
    (he : ∀ z ∈ cut r, H h p z (P z) = 0)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi)
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re)
    (ht : ∀ z s t : ℂ, 0 < z.im → H h p z s = 0 → H h p z t = 0 →
      0 < s.im → s.im < Real.pi → 0 < (s * Complex.exp s).im → t.re = s.re → t = s)
    (hz : z ∈ cut r) (hu : H h p z t = 0) (ht' : t.re = (P z).re) : t = P z := by
  have hb {w u : ℂ} (hw' : 0 < w.im) (hf : H h p w u = 0)
      (hq : u.re = (P w).re) : u = P w :=
    ht _ _ _ hw' (he w (Or.inl hw'.ne')) hf (hi w hw').1 (hi w hw').2
      (angle_pos hh hw hp' hr ha he hi (by simpa using hx 1 one_pos) hw') hq
  have hc := branch_conj hr ha hx hz
  rcases lt_trichotomy 0 z.im with hpos|hz₀|hneg
  · exact hb hpos hu ht'
  · rw [Complex.conj_eq_iff_im.mpr hz₀.symm] at hc
    exact real_no_tie (κ := square hh hw hp hp') (he z hz) hu (Complex.conj_eq_iff_im.mp hc) ht'
  have hv := hb (show 0 < (conj z).im by simpa using hneg) (root_conj hu)
    (by rw [← hc]; exact ht')
  exact (starRingEnd ℂ).injective (hv.trans hc.symm)

lemma regular_branch {κ : Fluid} {D : Set ℂ} (ho : IsOpen D) (ha : AnalyticOnNhd ℂ P D)
    (he : ∀ z ∈ D, κ.H z (P z) = 0) (hz : z ∈ D) :
    critical κ (P z) ≠ 0 := by
  have hb := H_ne (he _ hz)
  have hv := (analyticActivity hb).differentiableAt.hasDerivAt.comp z
    (ha z hz).differentiableAt.hasDerivAt
  have hd := hv.congr_of_eventuallyEq (f₁ := fun w => w) (by
    filter_upwards [ho.eventually_mem hz] with w hw using (activity_eq (he _ hw)).symm)
  have h := hd.unique (hasDerivAt_id' z)
  rw [activity_deriv hb] at h
  intro hc
  simp [hc] at h

end
end MayerRatios.Barrier
