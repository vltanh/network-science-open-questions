module

public import MayerRatios.CutTest
public import MayerRatios.SwitchTranslate

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Switch Barrier Threshold

namespace Switch

variable {p : ℝ}

lemma safe (hp : 0 < p) (hp' : p ≤ 1) (hk : ratio p ≤ threshold) :
    ¬ Cut.across (square one_pos le_rfl hp hp') 0 := by
  let κ := square one_pos le_rfl hp hp'
  rintro ⟨z,hz,s,t,hy,hπ,hs,ht,h⟩
  rw [add_zero] at h
  have hact : g p s = (z:ℂ) := activity_eq (κ := κ) hs
  obtain ⟨_,hsin,hg⟩ := phaseJ hp hp' hy.le hπ
  have hj : J p s = 0 := by
    rw [hact,Complex.ofReal_im] at hg
    have hd : p * ‖Phase.R p s‖^2 ≠ 0 :=
      mul_ne_zero hp.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr (Phase.R_ne hp hp' hy.le hπ)))
    have h₁ := (div_eq_zero_iff.mp hg.symm).resolve_right hd
    exact (mul_eq_zero.mp h₁).resolve_left (mul_pos (Real.exp_pos _) hy).ne'
  have hT : 0 ≤ T s := by
    have h₀ := (Phase.gfactor hp s).symm.trans hact
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne'),
      div_eq_iff (Phase.R_ne hp hp' hy.le hπ)] at h₀
    rw [h₀,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,(Phase.components p s).2] at hsin
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos (Real.exp_pos s.re) hy)
    rw [← hsin]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hz.le hp.le)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Phase.qpos hp hp' _))
        (Real.sin_pos_of_pos_of_lt_pi hy hπ).le)
  obtain ⟨hb,hx,ho⟩ := atBoundary hp hp' hy hπ hT hj
  have hu := (translated hp hp' hy hπ hb ho).2
  rw [← hx,s.re_add_im,hact] at hu
  apply lowOdds hy hπ hb (ho.symm.trans_le hk)
  refine ⟨t-(s.re:ℂ),?_,by simpa using h⟩
  change H 1 p z t = 0 at ht
  rw [← hu,add_sub_cancel,ht,mul_zero]

lemma crosses (hp : 0 < p) (hp' : p ≤ 1) (hk : threshold < ratio p) :
    Cut.across (square one_pos le_rfl hp hp') 0 := by
  let κ := square one_pos le_rfl hp hp'
  obtain ⟨y,b,hy,hπ,hc,hb,ho,w,hw,hw'⟩ := highOdds hk
  let x := abscissa y b
  have hb' : admissible y b := ⟨hb.le,by positivity⟩
  let z := -((1+2*b*c y)*Real.exp x/(Real.sinc y*p))
  have hz : z < 0 := neg_neg_of_pos (div_pos (mul_pos hb'.2 (Real.exp_pos _))
    (mul_pos (sinc_gt hy hπ) hp))
  have he : activity κ (post x y) = (z:ℂ) := by
    rw [show z = -((1+2*b*c y)*Real.exp x/(Real.sinc y*p)) from rfl,Complex.ofReal_neg]
    exact (translated hp hp' hy hπ hb' ho).1
  have ht : κ.H (activity κ (post x y)) (x+w) = 0 := by
    have h := ((translated hp hp' hy hπ hb' ho).2 w).trans hw
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (sinc_gt hy hπ).ne')
  have hn : κ.β (post x y) ≠ 0 :=
    (phaseJ hp hp' (by simpa using hy.le) (by simpa using hπ)).1
  refine ⟨z,hz,post x y,x+w,by simpa,by simpa,?_,?_,by simpa using hw'⟩
  · rw [← he]
    exact H_activity hn
  · rwa [← he]

end Switch

set_option maxHeartbeats 800000 in
/-- At full width there is a sharp transition in the limiting location of partition zeros. -/
theorem barrierTransition :
    let K := sInf {r : ℝ | ∃ y b : ℝ, 0 < y ∧ y < Real.pi ∧
      (0 < -Real.cos y ∧ 0 < b ∧ ∃ v : ℝ, Real.pi < v ∧ 1+2*b*Real.cos v = 0 ∧
        Real.sinc y*v = 2*b*(-Real.cos y)*Real.sin v) ∧
      r = b*Real.exp ((-Real.cos y+b)/Real.sinc y)/(1+2*b*(-Real.cos y))}
    0 < K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ((1-p)/p ≤ K → ∀ A : Set ℂ, IsCompact A →
        (∀ z ∈ A, z.im ≠ 0 ∨ -radius (barrier 1 p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ A, gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (K < (1-p)/p → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L))) A (η*L)) := by
  refine ⟨Switch.critical,?_⟩
  intro p hp hp'
  let κ := square one_pos le_rfl hp hp'
  obtain ⟨hf,hl⟩ := law_laplace κ
  obtain ⟨P,hb,_⟩ := Cut.principal κ
  constructor
  · intro hk A hA h
    exact withoutZeros hf hl (Cut.dominant hb (safe hp hp' hk)) A hA (fun ⦃z⦄ hz => h z hz)
  intro hk
  have h := Cut.many hb (crosses hp hp' hk)
  exact h

end
end MayerRatios
