module

public import MayerRatios.CutMove

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- The horizontal separation of a pair persists with arbitrary strict slack. -/
lemma persists (he : same κ s t) (hd : 0 ≤ d) (hl : s.re + d < t.re) :
    ∀ᶠ u in 𝓝 s, ∃ v, same κ u v ∧ u.re + d < v.re := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp [same] at he
    simp [he,hd.not_gt] at hl
  let f := fun x y : ℂ => y * κ.β x - x * κ.β y
  have hb : Differentiable ℂ κ.β := fun z => (κ.analytic z).differentiableAt
  have hc : Continuous (fun p : ℂ × ℂ => f p.1 p.2) := by
    have := hb.continuous
    unfold f
    fun_prop
  have hf (x : ℂ) : Differentiable ℂ (f x) := by unfold f; fun_prop
  obtain ⟨b,hb',hbt⟩ := exists_between hl
  have ho : IsOpen {y : ℂ | b < y.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := Switch.persistent hc hf (b := s) (v := 0) (by simp [f,hs])
    (w := t) (sub_eq_zero.mpr he) ho hbt
  filter_upwards [h, (Complex.continuous_re.tendsto s).add_const d |>.eventually
    (eventually_lt_nhds hb')] with u hu hu'
  obtain ⟨v,hv,e⟩ := hu
  exact ⟨v,sub_eq_zero.mp e,hu'.trans hv⟩

def strictSide (u : ℝ → ℝ) := {s : ℂ | |s.im| < Real.pi ∧ -s.re < u |s.im|}

lemma strictOpen (hc : CurveData κ u) : IsOpen (strictSide u) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro s hs
  have hi : Continuous (fun s : ℂ => |s.im|) := Complex.continuous_im.abs
  have h := (hi.tendsto s).eventually (eventually_lt_nhds hs.1)
  have ht : Tendsto (fun w : ℂ => |w.im|) (𝓝 s) (𝓝[Set.Ico 0 Real.pi] |s.im|) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi.tendsto _,h.mono fun _ hy => ⟨abs_nonneg _,hy⟩⟩
  have hu := (hc.cont _ ⟨abs_nonneg _,hs.1⟩).tendsto.comp ht
  exact h.and ((Complex.continuous_re.neg.tendsto s).eventually_lt hu hs.2)

lemma conjugatePair (he : same κ s t) : same κ (conj s) (conj t) := by
  simpa only [same,map_mul,Concave.reflect] using congrArg (fun w : ℂ => conj w) he

lemma otherRoot {x : ℝ} (hs : κ.H (x:ℂ) s = 0) (h : same κ s t) :
    κ.H (x:ℂ) t = 0 := by
  have h' := (same_iff (H_ne hs)).mp h
  rwa [activity_eq hs] at h'

/-- An interior point of the upper strip region comes from a nonreal activity. -/
lemma displacement (hb : Branch κ P r)
    (hi : P '' {z : ℂ | 0 < z.im} = imageSide u)
    (hd : 0 ≤ d) (hy : 0 < s.im) (hp : s.im < Real.pi)
    (hu : -s.re = u s.im) (he : same κ s t) (hl : s.re + d < t.re) :
    overtakes κ P d := by
  have h : Tendsto (fun x : ℝ => s + (x:ℂ)) (𝓝[>] 0) (𝓝 s) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0)
      (x := 0)).tendsto.const_add s
  obtain ⟨x,⟨w,hw,hw'⟩,hx⟩ := ((h.eventually (persists he hd hl)).and self_mem_nhdsWithin).exists
  have hh : s + (x:ℂ) ∈ imageSide u := by
    simp only [imageSide,Set.mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
      Complex.add_re,Complex.ofReal_re,hy,hp,true_and]
    linarith [show 0 < x from hx]
  obtain ⟨z,hz,hz'⟩ := hi.symm.subset hh
  have h₁ := hb.root z (Or.inl (ne_of_gt (show 0 < z.im from hz)))
  rw [hz'] at h₁
  have h₂ := (same_iff (H_ne h₁)).mp hw
  rw [activity_eq h₁] at h₂
  exact ⟨z,hz,w,h₂,hz'.symm ▸ hw'⟩

end
end MayerRatios.Cut
