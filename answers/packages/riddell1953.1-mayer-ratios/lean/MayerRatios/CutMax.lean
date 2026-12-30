module

public import MayerRatios.CutPhase
public import MayerRatios.CutInterior

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- Approach the real endpoint along the upper curve if the maximum occurs there. -/
lemma endpoint (hc : CurveData κ u) (hd : 0 ≤ d)
    (hy : 0 ≤ s.im) (hp : s.im < Real.pi) (hu : -s.re = u s.im)
    (he : same κ s t) (hl : s.re + d < t.re) : across κ d := by
  have h₀ {w v : ℂ} (hh : 0 < w.im) (hh' : w.im < Real.pi) (hw : -w.re = u w.im)
      (hw' : same κ w v) (hv : w.re + d < v.re) : across κ d := by
    obtain ⟨x,hx,h⟩ := (negative hc hh hh').mpr hw
    exact ⟨x,hx,w,v,hh,hh',h,otherRoot h hw',hv⟩
  rcases hy.eq_or_lt with h|h
  · have hu' : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) := by
      refine (hc.cont 0 ⟨le_rfl,Real.pi_pos⟩).tendsto.mono_left ?_
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)] with y hy hy'
      exact ⟨(show 0 < y from hy).le,hy'⟩
    have ha : Tendsto (fun y => Curve.pt (-u y) y) (𝓝[>] (0:ℝ)) (𝓝 s) := by
      have hx : -u 0 = s.re := by rw [h,← hu,neg_neg]
      have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hu'.neg).add
        ((Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.mul_const
          Complex.I)
      rw [hx,h,Complex.re_add_im] at ht
      simpa only [← h,Function.comp_def,Curve.pt,Complex.ofReal_neg] using! ht
    obtain ⟨y,⟨v,hv,hv'⟩,h₁,h₂⟩ := ((ha.eventually (persists he hd hl)).and
      (Filter.Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds))).exists
    exact h₀ (by simpa using (show 0 < y from h₁)) (by simpa using h₂) (by simp) hv hv'
  exact h₀ h hp hu he hl

lemma boundary (hc : CurveData κ u) (hd : 0 ≤ d)
    (hs : s ∈ closedSide u) (he : same κ s t) (hl : s.re + d < t.re)
    (hu : -s.re = u |s.im|) : across κ d := by
  rcases le_total 0 s.im with h|h
  · exact endpoint hc hd h (lt_of_le_of_lt (le_abs_self _) hs.1) (by rwa [abs_of_nonneg h] at hu)
      he hl
  exact endpoint hc hd (by simpa) (by simpa [abs_of_nonpos h] using hs.1)
    (by simpa [abs_of_nonpos h] using hu) (conjugatePair he) hl

end
end MayerRatios.Cut
