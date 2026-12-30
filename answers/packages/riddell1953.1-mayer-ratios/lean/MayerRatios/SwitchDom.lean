module

public import MayerRatios.SwitchTranslate
public import MayerRatios.SwitchCompact
public import MayerRatios.SwitchReal
public import MayerRatios.SwitchInverse

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

/-- Every nontrivial pair can be perturbed to increase its horizontal separation. -/
theorem separate (hp : 0 < p) (hp' : p ≤ 1) (he : pair p s t) (hn : s ≠ t)
    {U : Set ℂ} (ho : IsOpen U) (hu : s ∈ U) :
    ∃ s' ∈ U, ∃ t', pair p s' t' ∧ t.re-s.re < t'.re-s'.re := by
  let κ := square one_pos le_rfl hp hp'
  let ff := fun (x : ℝ) (z : ℂ) => (z + (t-s+x))*κ.β z - z*κ.β (z + (t-s+x))
  have hk : Differentiable ℂ κ.β := fun z => (κ.analytic z).differentiableAt
  have hc : Continuous (fun u : ℝ × ℂ => ff u.1 u.2) := by
    have := hk.continuous
    unfold ff
    fun_prop
  have hd (x : ℝ) : Differentiable ℂ (ff x) := by unfold ff; fun_prop
  have h₀ : ff 0 0 ≠ 0 := by simpa [ff] using sub_ne_zero.mpr (Ne.symm hn)
  have hs : ff 0 s = 0 := by
    simp only [ff,Complex.ofReal_zero,add_zero,add_sub_cancel]
    exact sub_eq_zero.mpr he
  have hv : ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ u ∈ U, ff x u = 0 :=
    (persistent hc hd h₀ hs ho hu).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,⟨u,hu,hx⟩,hx'⟩ := (hv.and self_mem_nhdsWithin).exists
  refine ⟨u,hu,u+(t-s+x),sub_eq_zero.mp hx,?_⟩
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  linarith [show 0 < x from hx']

lemma noCross (hp : 0 < p) (hp' : p ≤ 1) (hk : ratio p ≤ threshold)
    (hs : s ∈ region p) (hy : 0 < s.im) (hj : J p s = 0) : noRight p s := by
  obtain ⟨hy',_,hn⟩ := strip hp hp' hs
  obtain ⟨hb,hx,ho⟩ := atBoundary hp hp' hs hy hj
  have hh := lowOdds hy hy' hb (ho.symm.trans_le hk)
  have hu := (translated hp hp' hy hy' hb ho).2
  rw [← hx,s.re_add_im] at hu
  intro t ht
  have he := (pair_iff hn).mp ht
  by_contra! h
  apply hh
  refine ⟨t-(s.re:ℂ),?_,by simpa using h⟩
  rw [← hu,add_sub_cancel,he,mul_zero]

lemma openRegion (p : ℝ) : IsOpen {s : ℂ | 0 < s.im ∧ s.im < Real.pi ∧
    0 < T s ∧ 0 < J p s} := by
  have h : Continuous T := by unfold T c; fun_prop
  have h' : Continuous (J p) := by unfold J c q; fun_prop
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
    ((isOpen_lt continuous_const h).inter (isOpen_lt continuous_const h')))

lemma onRegion (hp : 0 < p) (hp' : p ≤ 1) (hk : ratio p ≤ threshold)
    (hs : s ∈ region p) : noRight p s := by
  intro t ht
  by_contra! hh
  let δ := t.re-s.re
  have hd : 0 < δ := sub_pos.mpr hh
  let f (x : ℂ × ℂ) := x.2.re-x.1.re
  obtain ⟨⟨u,v⟩,⟨hu,he,hg⟩,hm⟩ := (compactPairs hp hp' hd).exists_isMaxOn
    ⟨(s,t),hs,ht,by dsimp [δ]; linarith⟩ (show Continuous f by unfold f; fun_prop).continuousOn
  change u.re+δ ≤ v.re at hg
  have h : u.re < v.re := by linarith
  have hy : 0 < u.im := hu.1.lt_of_ne fun e =>
    h.not_ge (realSide hp hp' hu e.symm _ he)
  have hj : 0 < J p u := hu.2.2.2.lt_of_ne fun e =>
    h.not_ge (noCross hp hp' hk hu hy e.symm _ he)
  have hT : 0 < T u := hu.2.2.1.lt_of_ne fun h => by
    rw [J,← h,mul_zero,zero_sub] at hj
    exact (Phase.qpos hp hp' u.re).not_gt (neg_pos.mp hj)
  have hne : u ≠ v := fun h₁ => h.ne (congrArg Complex.re h₁)
  obtain ⟨w,⟨hw,hπ,hw',hj'⟩,a,ha,hf⟩ := separate hp hp' he hne (openRegion p)
    ⟨hy,(strip hp hp' hu).1,hT,hj⟩
  exact hf.not_ge (hm (show (w,a) ∈ {x : ℂ × ℂ | x.1 ∈ region p ∧ pair p x.1 x.2 ∧
    x.1.re+δ ≤ x.2.re} from ⟨⟨hw.le,hπ.le,hw'.le,hj'.le⟩,ha,by dsimp; linarith⟩))

/-- On and below the threshold the continued root cannot lose dominance. -/
theorem dominates (hp : 0 < p) (hp' : p ≤ 1) (hk : ratio p ≤ threshold)
    (hs : 0 < s.im) (hy : s.im < Real.pi) (ht : 0 < (s * Complex.exp s).im)
    (hz : 0 < (g p s).im) (he : pair p s t) (hn : t ≠ s) : t.re < s.re := by
  have h₀ := pressureInside hp hp' hs hy ht hz
  obtain ⟨u,⟨hu,hπ,hu',hj⟩,v,hv,h⟩ := separate hp hp' he hn.symm (openRegion p)
    ⟨hs,hy,h₀.1,h₀.2⟩
  have h₁ := onRegion hp hp' hk (s := u) ⟨hu.le,hπ.le,hu'.le,hj.le⟩ v hv
  linarith

end
end MayerRatios.Switch
