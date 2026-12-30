module

public import MayerRatios.CutImage
public import MayerRatios.CutMax
public import MayerRatios.CutCompact

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- Comparison at negative real activity detects any positive excess in the upper half-plane. -/
theorem comparison (hb : Branch κ P r) (hd : 0 ≤ d) :
    overtakes κ P d ↔ across κ d := by
  obtain ⟨u,hc⟩ := curve κ
  have him := image hc hb
  constructor
  · rintro ⟨z,hz,t,ht,hl⟩
    have hs := him.subset (show P z ∈ P '' {z : ℂ | 0 < z.im} from ⟨z,hz,rfl⟩)
    have hs' : P z ∈ closedSide u := by
      simp only [closedSide,Set.mem_ofPred_eq,abs_of_pos hs.1]
      exact ⟨hs.2.1,hs.2.2.le⟩
    let δ := t.re-(P z).re
    have hp : d < δ := by unfold δ; linarith
    let gain := fun w : ℂ × ℂ => w.2.re - w.1.re
    let K := {w : ℂ × ℂ | w.1 ∈ closedSide u ∧ same κ w.1 w.2 ∧ w.1.re+δ ≤ w.2.re}
    have hm : (P z,t) ∈ K := ⟨hs',shared (hb.root _ (Or.inl hz.ne')) ht,by unfold δ; simp⟩
    obtain ⟨⟨s,v⟩,⟨h₁,h₂,h₃⟩,h₄⟩ := (compactPairs hc (hd.trans_lt hp)).exists_isMaxOn
      ⟨_,hm⟩ (show Continuous gain by unfold gain; fun_prop).continuousOn
    change s.re + δ ≤ v.re at h₃
    have he : s.re+d < v.re := by linarith
    apply boundary hc hd h₁ h₂ he
    by_contra hn
    have hs₀ : s ≠ v := by rintro rfl; linarith
    obtain ⟨a,ha,b,hb',hf⟩ := separate κ h₂ hs₀ (strictOpen hc)
      ⟨h₁.1,lt_of_le_of_ne h₁.2 hn⟩
    have hm' : (a,b) ∈ K := ⟨⟨ha.1,ha.2.le⟩,hb',by dsimp; linarith⟩
    exact hf.not_ge (h₄ hm')
  rintro ⟨x,hx,s,t,hy,hp,hs,ht,hl⟩
  have hu := (negative hc hy hp).mp ⟨x,hx,hs⟩
  exact displacement hb him hd hy hp hu (shared hs ht) hl

end
end MayerRatios.Cut
