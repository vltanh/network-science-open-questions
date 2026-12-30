module

public import MayerRatios.CutComparison
public import MayerRatios.CutMove

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- If the comparison passes everywhere on the cut, the continued pressure dominates. -/
theorem dominant (hb : Branch κ P r) (hn : ¬ across κ 0) :
    ∀ z ∈ cut r, κ.Leads z (P z) := by
  have h₀ := (comparison hb le_rfl).not.mpr hn
  have h₁ {z w : ℂ} (hz : 0 < z.im) (hw : κ.H z w = 0)
      (he : w.re = (P z).re) : w = P z := by
    by_contra hne
    have hu : z ∈ Switch.upper := hz
    have hP : ∀ z ∈ Switch.upper, κ.H z (P z) = 0 :=
      fun _ hz => hb.root _ (Switch.upper_cut _ hz)
    obtain ⟨V,hV,hvo,hvz⟩ := _root_.mem_nhds_iff.mp
      (Switch.localInverse Switch.upperOpen (hb.analytic.mono (Switch.upper_cut _)) hP hu)
    obtain ⟨s,hs,t,ht',h'⟩ := separate κ (shared (hP _ hu) hw) (Ne.symm hne) hvo hvz
    obtain ⟨hb',hu',hh⟩ := hV hs
    refine h₀ ⟨_,hu',t,(same_iff hb').mp ht',?_⟩
    rw [hh]
    linarith
  refine lead_cut hb.pos hb.analytic hb.root ?_
  intro z hz t ht he
  have hc := branch_conj hb.pos hb.analytic hb.real hz
  rcases lt_trichotomy 0 z.im with hp|h|hm
  · exact h₁ hp ht he
  · rw [Complex.conj_eq_iff_im.mpr h.symm] at hc
    exact real_no_tie (hb.root _ hz) ht (Complex.conj_eq_iff_im.mp hc) he
  have hv := h₁ (show 0 < (conj z).im by simpa using hm) (Concave.otherRoot ht)
    (by rw [← hc]; exact he)
  exact (starRingEnd ℂ).injective (hv.trans hc.symm)

end
end MayerRatios.Cut
