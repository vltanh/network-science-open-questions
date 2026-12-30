module

public import MayerRatios.BarrierOverInverse

@[expose] public section

namespace MayerRatios.Barrier.Over

open Filter Topology Finset MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

def axis (y : ℝ) := I * (y:ℂ)

def rotate (ξ c : ℂ) := (1 + I*c)*ξ

lemma axis_re (y : ℝ) : (axis y).re = 0 := by simp [axis]

lemma axis_zero : axis 0 = 0 := by simp [axis]

lemma rotate_zero (ξ : ℂ) : rotate ξ 0 = ξ := by simp [rotate]

lemma rotate_deriv (ξ : ℂ) : HasDerivAt (rotate ξ) (I*ξ) 0 := by
  unfold rotate
  simpa only [mul_one] using!
    (((hasDerivAt_id' (0:ℂ)).const_mul I).const_add 1).mul_const ξ

lemma g_deriv {h : ℝ} {w : ℂ} (hd : D h w ≠ 0) :
    HasDerivAt (g h 0) (A h w / D h w ^ 2) w := by
  unfold g
  simpa using! (hasDerivAt_const w (1:ℂ)).fun_div (D_deriv h w) hd

lemma ratio_negative {h : ℝ} (hh : 0 < h) {E : ℂ} (hE : E.im < 0) :
    (I * (1+E) / (1+(1+(h:ℂ))*E)).re < 0 := by
  have hn : 1+(1+(h:ℂ))*E ≠ 0 := by
    have hu : (1+(1+(h:ℂ))*E).im < 0 := by
      simpa [mul_im] using mul_neg_of_pos_of_neg (by positivity : 0 < 1+h) hE
    exact fun h0 => by simp [h0] at hu
  rw [div_re, ← add_div]
  refine div_neg_of_neg_of_pos ?_ (normSq_pos.mpr hn)
  rw [I_mul_re,I_mul_im]
  convert mul_neg_of_pos_of_neg hh hE using 1
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im]
  ring

lemma turn_negative {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (hy' : h*y < Real.pi) :
    (I * D h (axis y) / A h (axis y)).re < 0 := by
  let E := exp (-(h:ℂ)*axis y)
  have hE : E.im < 0 := by
    have hi : (-(h:ℂ)*axis y).im = -(h*y) := by simp [axis, mul_im]
    unfold E
    rw [exp_im, hi, Real.sin_neg]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hh hy) hy'))
  have he : exp (-(1+(h:ℂ))*axis y) = exp (-axis y)*E := by
    unfold E
    rw [← exp_add]
    congr 1
    ring
  have hd : D h (axis y) = exp (-axis y)*(1+E) := by rw [D,he]; ring
  have ha : A h (axis y) = exp (-axis y)*(1+(1+(h:ℂ))*E) := by rw [A,he]; ring
  rw [hd,ha,mul_left_comm I, mul_div_mul_left _ _ (exp_ne_zero _)]
  exact ratio_negative hh hE

/-- Derivative of the inverse in the direction tangent to the activity circle. -/
lemma turn_deriv {h : ℝ} {W : ℂ × ℂ → ℂ} {w : ℂ} (hd : D h w ≠ 0)
    (hl : ∀ᶠ u in 𝓝 w, W (0,g h 0 u) = u)
    (ha : AnalyticAt ℂ W (0,g h 0 w)) :
    HasDerivAt (fun c => W (0,rotate (g h 0 w) c)) (I * D h w / A h w) 0 := by
  let F := fun z => W ((0:ℂ),z)
  have hF : AnalyticAt ℂ F (g h 0 w) :=
    ha.comp (x := g h 0 w) (f := fun z => ((0:ℂ),z)) (by fun_prop)
  have hf := hF.differentiableAt.hasDerivAt
  have h₁ : deriv F (g h 0 w) * (A h w / D h w ^ 2) = 1 :=
    (hf.comp w (g_deriv hd)).unique ((hasDerivAt_id' w).congr_of_eventuallyEq hl)
  rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hd), one_mul] at h₁
  have hn : A h w ≠ 0 := by
    intro he
    rw [he, mul_zero] at h₁
    exact pow_ne_zero 2 hd h₁.symm
  refine (hf.comp_of_eq 0 (rotate_deriv (g h 0 w)) (rotate_zero _).symm).congr_deriv ?_
  rw [show g h 0 w = 1 / D h w by simp [g]] at h₁ ⊢
  field_simp
  linear_combination h₁

lemma negative_right {F : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt F v 0) (h₀ : F 0 = 0)
    (hv : v < 0) : ∀ᶠ c in 𝓝[>] (0:ℝ), F c < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [hs.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with c hc hc'
  change slope F 0 c < 0 at hc
  rw [slope_def_field, h₀, sub_zero, sub_zero] at hc
  exact neg_of_div_neg_left hc (le_of_lt hc')

/-- A small turn of a point on the imaginary pressure axis moves the inverse left. -/
lemma direction {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {W : ℂ × ℂ → ℂ}
    (hL : ∀ᶠ w in 𝓝 0, W (0,g h 0 w) = w)
    (hA : ∀ z ∈ ball (1/2 : ℂ) r, AnalyticAt ℂ W (0,z)) :
    ∃ y c : ℝ, 0 < c ∧ D h (axis y) ≠ 0 ∧
      let ξ := rotate (g h 0 (axis y)) c
      ξ ∈ ball (1/2 : ℂ) r ∧ (W (0,ξ)).re < 0 := by
  have ht : Tendsto axis (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous axis := by unfold axis; fun_prop
    simpa only [axis_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hg : Tendsto (fun y => g h 0 (axis y)) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
    have ht' := (g_deriv (D_zero_ne h)).continuousAt.tendsto.comp ht
    rwa [show g h 0 0 = 1/2 by simp [g,D_zero]] at ht'
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0, h*y < Real.pi := by
    have hh' : Continuous (fun y : ℝ => h*y) := by fun_prop
    exact ((hh'.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.pi_pos))).filter_mono
      nhdsWithin_le_nhds
  have hd := ((D_analytic h 0).continuousAt.tendsto.comp ht).eventually_ne (D_zero_ne h)
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  obtain ⟨y,hy,hys,hd',hl,hb⟩ := (hpos.and (hm.and (hd.and
      ((ht.eventually hL.eventually_nhds).and (hg.eventually (ball_mem_nhds _ hr)))))).exists
  let ξ := g h 0 (axis y)
  have ha := turn_deriv hd' hl (hA ξ hb)
  have ha' : HasDerivAt (fun c : ℂ => W (0,rotate ξ c))
      (I*D h (axis y) / A h (axis y)) ((0:ℝ):ℂ) := by rw [ofReal_zero]; exact ha
  have hzero : (W (0,rotate ξ ((0:ℝ):ℂ))).re = 0 := by
    rw [ofReal_zero,rotate_zero,show W (0,ξ) = axis y from hl.self_of_nhds,axis_re]
  have hu := negative_right ha'.real_of_complex hzero (turn_negative hh hy hys)
  have hc : Continuous (fun c : ℝ => rotate ξ c) := by unfold rotate; fun_prop
  have hm' : ∀ᶠ c : ℝ in 𝓝[>] 0, rotate ξ c ∈ ball (1/2 : ℂ) r := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (hc.tendsto 0).eventually (isOpen_ball.mem_nhds (by
      rw [ofReal_zero,rotate_zero]; exact hb))
  obtain ⟨c, hcp, hcb, hcu⟩ := (hpos.and (hm'.and hu)).exists
  exact ⟨y,c,hcp,hd',hcb,hcu⟩

end
end MayerRatios.Barrier.Over
