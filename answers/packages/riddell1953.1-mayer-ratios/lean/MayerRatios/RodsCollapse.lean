module

public import MayerRatios.RodsFacing
public import MayerRatios.RodsIsolate

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Collapse

variable {τ : Measure ℝ}

def polynomial (a r s q : ℝ) (u z : ℂ) : ℂ :=
  let A := u^2 + u*z
  let B := (a:ℂ)*z
  let C := u*z + (a:ℂ)*z^2
  A^2 + 2*A*(B+C) + (q:ℂ)*B^2 + 2*(s:ℂ)*B*C + (r:ℂ)*C^2

lemma scale (ht : Thresholds 1 τ) {x h d : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hw : h < 1) (hd : 1 ≤ d) (hl : d < 1+h)
    {t : ℝ} (hp : 0 < t) (z : ℂ) :
    evaluate τ z (facing x h d (allowed τ d) t) =
      (t:ℂ)^4 * polynomial (allowed τ d) (allowed τ x) (allowed τ (x+h))
        (allowed τ (x+2*h)) (t:ℂ)⁻¹ z := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [facingValue ht hx hh hw hd hl]
  dsimp only [polynomial]
  field_simp

lemma limit (a r s q : ℝ) (z : ℂ) :
    polynomial a r s q 0 z = (a:ℂ)^2*z^2*((q:ℂ)+2*(s:ℂ)*z+(r:ℂ)*z^2) := by
  dsimp only [polynomial]
  ring

lemma root {r s q : ℝ} (a : ℝ) (hr : 0 < r) (hn : s^2 < r*q) :
    ∃ z : ℂ, 0 < z.im ∧ polynomial a r s q 0 z = 0 := by
  let y := Real.sqrt (r*q-s^2)
  have hy : 0 < y := Real.sqrt_pos.mpr (sub_pos.mpr hn)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hy' : (y:ℂ)^2 = (r:ℂ)*q-(s:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hn.le)
  refine ⟨(-(s:ℂ)+y*Complex.I)/r,?_,?_⟩
  · simp [Complex.div_im,Complex.normSq_apply]
    positivity
  rw [limit]
  apply mul_eq_zero.mpr
  right
  field_simp
  linear_combination (norm := ring) -(hy') + (y:ℂ)^2 * Complex.I_sq

lemma nonzero {a r s q : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    polynomial a r s q 0 1 ≠ 0 := by
  rw [limit]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne'))
    (one_pow _ |>.trans_ne one_ne_zero))
  simp only [one_pow,mul_one]
  exact_mod_cast (show q+2*s+r ≠ 0 from by positivity)


lemma entire (a r s q : ℝ) (u : ℂ) : Differentiable ℂ (polynomial a r s q u) := by
  unfold polynomial
  fun_prop

lemma jointly (a r s q : ℝ) : Continuous (fun p : ℂ × ℂ => polynomial a r s q p.1 p.2) := by
  unfold polynomial
  fun_prop

lemma tendsto_poly (P : ℂ → ℂ → ℂ) (hp : Continuous (fun p : ℂ × ℂ => P p.1 p.2))
    (w : ℂ) :
    Tendsto (fun x : ℕ × ℂ => P ((x.1:ℝ):ℂ)⁻¹ x.2)
      (atTop ×ˢ 𝓝 w) (𝓝 (P 0 w)) := by
  have hu : Tendsto (fun m : ℕ => ((m:ℝ):ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hx : Tendsto (fun x : ℕ × ℂ => (((x.1:ℝ):ℂ)⁻¹,x.2))
      (atTop ×ˢ 𝓝 w) (𝓝 ((0:ℂ),w)) := (hu.comp tendsto_fst).prodMk_nhds tendsto_snd
  exact (hp.tendsto ((0:ℂ),w)).comp hx

lemma exists_bad {a r s q : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hn : s^2 < r*q) :
    ∃ t : ℝ, 0 < t ∧ ∃ z : ℂ, 0 < z.im ∧ polynomial a r s q (t:ℂ)⁻¹ z = 0 := by
  by_contra! h
  let F (m : ℕ) := polynomial a r s q ((m:ℝ):ℂ)⁻¹
  have hd := entire a r s q
  obtain ⟨z,hz,he⟩ := root a hr hn
  refine isolated (F := F) (U := {w : ℂ | 0 < w.im}) (hd 0)
    (nonzero ha hr hs hq) (isOpen_lt continuous_const Complex.continuous_im) ?_ ?_ hz he
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact ⟨hd _,fun w hw => h _ (by exact_mod_cast hm : 0 < (m:ℝ)) w hw⟩
  exact tendsto_poly _ (jointly a r s q)

end Collapse

end
end MayerRatios.Rods
