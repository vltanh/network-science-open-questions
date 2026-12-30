module

public import MayerRatios.SlitDefs

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma leading_re (x y : ℝ) :
    (leading (vertical x y)).re =
      Real.exp (-x) * (Real.cos y + Real.exp (-x) * Real.cos (2*y)) := by
  simp [leading,vertical,Complex.exp_re]
  rw [show -(2*x) = -x + -x by ring,Real.exp_add]
  ring

private lemma leading_im (x y : ℝ) :
    (leading (vertical x y)).im =
      -(Real.exp (-x) * Real.sin y) * (1 + 2 * Real.exp (-x) * Real.cos y) := by
  simp [leading,vertical,Complex.exp_im]
  rw [show -(2*x) = -x + -x by ring,Real.exp_add,Real.sin_two_mul]
  ring

private lemma top_zero (x : ℝ) : (leading (horizontal x)).im = 0 := by
  simp [horizontal,leading_im]

private lemma top_correction (x : ℝ) : (correction (horizontal x)).im < 0 := by
  simp [horizontal,vertical,correction,Complex.exp_re,Complex.exp_im]
  positivity

private lemma right_factor (y : ℝ) : 0 < 1 + 2 * Real.exp (-2) * Real.cos y := by
  have h : Real.exp (-2) < 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by linarith only [Real.add_one_le_exp 2])
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos y)
    (Real.exp_pos (-2)).le,h]

private lemma right_nonpos {y : ℝ} (hy : y ∈ Set.Icc 0 Real.pi) :
    (leading (vertical 2 y)).im ≤ 0 := by
  rw [leading_im]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2))) (right_factor _).le

private lemma left_re {y : ℝ} (hy : y ∈ Set.Icc (5*Real.pi/6) Real.pi) :
    0 < (leading (vertical (-2) y)).re := by
  have h : 1/2 ≤ Real.cos (2*y) := by
    rw [← Real.cos_pi_div_three,← Real.cos_two_pi_sub (2*y)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [hy.1,hy.2,Real.pi_pos]
  rw [leading_re,neg_neg]
  apply mul_pos (Real.exp_pos _)
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos 2).le,Real.add_one_le_exp 2,
    Real.neg_one_le_cos y]

private lemma left_im : 0 < (leading (vertical (-2) (5*Real.pi/6))).im := by
  have h : Real.cos (5*Real.pi/6) ≤ -(1/2) := by
    rw [← Real.cos_pi_div_three,← Real.cos_pi_sub]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  have hs : 0 < Real.sin (5*Real.pi/6) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [leading_im,neg_neg]
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (Real.exp_pos _) hs))
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos 2).le,Real.add_one_le_exp 2]

private lemma compact_path {K : Set ℂ} (hk : IsCompact K) {P : ℝ → ℂ → Prop}
    (h : ∀ w ∈ K, ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 w, p.2 ∈ K → P p.1 p.2) :
    ∀ᶠ L in atTop, ∀ w ∈ K, P L w := by
  have ha : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝ˢ K, p.2 ∈ K → P p.1 p.2 :=
    hk.mem_prod_nhdsSet_of_forall h
  exact ha.curry.mono fun L hL w hw => hL.self_of_nhdsSet w hw hw

variable {T : ℝ → ℂ → ℂ}

private lemma limit_leading
    (hT : ∀ w, Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * (T p.1 p.2 - leading p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 (correction w))) (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => T p.1 p.2) (atTop ×ˢ 𝓝 w) (𝓝 (leading w)) := by
  have ha : Tendsto (fun p : ℝ × ℂ => ((p.1:ℂ)⁻¹)) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    simp_rw [← Complex.ofReal_inv]
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_fst)
  have hb : Continuous leading := by unfold leading; fun_prop
  have hc := (ha.mul (hT w)).add ((hb.tendsto w).comp tendsto_snd)
  rw [zero_mul,zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with p hp
  simp only [Function.comp_apply,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr hp.ne'),sub_add_cancel]

private lemma drop_im
    (hT : ∀ w, Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * (T p.1 p.2 - leading p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 (correction w))) {w : ℂ}
    (hw : (correction w).im < 0) :
    ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 w, (T p.1 p.2).im < (leading p.2).im := by
  have hc := ((Complex.continuous_im.tendsto _).comp (hT w)).eventually
    (eventually_lt_nhds hw)
  filter_upwards [hc,tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with p h hp
  simp only [Function.comp_apply,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,Complex.sub_im] at h
  exact sub_neg.mp (neg_of_mul_neg_right h hp.le)

/-- The path stays in the reciprocal domain and the final side crosses the positive real ray. -/
theorem arc_signs (T : ℝ → ℂ → ℂ)
    (hT : ∀ w, Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * (T p.1 p.2 - leading p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 (correction w))) :
    ∀ᶠ L in atTop,
      (∀ w ∈ arc, (T L w).im < 0 ∨ 0 < (T L w).re) ∧
      (T L (vertical (-2) Real.pi)).im < 0 ∧
      0 < (T L (vertical (-2) (5*Real.pi/6))).im := by
  have h₁ : ∀ᶠ L in atTop, ∀ w ∈ vertical 2 '' Set.Icc 0 Real.pi,
      (T L w).im < 0 ∨ 0 < (T L w).re := by
    apply compact_path (isCompact_Icc.image (show Continuous (vertical 2) by
      unfold vertical; fun_prop))
    rintro _ ⟨y,hy,rfl⟩
    have h := limit_leading hT (vertical 2 y)
    rcases hy.1.eq_or_lt with rfl|h₀
    · have hr : 0 < (leading (vertical 2 0)).re := by
        simp [leading_re]
        positivity
      filter_upwards [((Complex.continuous_re.tendsto _).comp h).eventually
        (eventually_gt_nhds hr)] with p hp
      exact fun _ => Or.inr hp
    rcases hy.2.eq_or_lt with rfl|hπ
    · filter_upwards [drop_im hT (top_correction 2)] with p hp
      rintro ⟨s,hs,he⟩
      rw [← he] at hp ⊢
      exact Or.inl (hp.trans_le (right_nonpos hs))
    have hi : (leading (vertical 2 y)).im < 0 := by
      rw [leading_im]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi h₀ hπ))) (right_factor y)
    filter_upwards [((Complex.continuous_im.tendsto _).comp h).eventually
      (eventually_lt_nhds hi)] with p hp
    exact fun _ => Or.inl hp
  have h₂ : ∀ᶠ L in atTop, ∀ w ∈ horizontal '' Set.Icc (-2) 2, (T L w).im < 0 := by
    apply compact_path (isCompact_Icc.image (show Continuous horizontal by
      unfold horizontal vertical; fun_prop))
    rintro _ ⟨x,_,rfl⟩
    filter_upwards [drop_im hT (top_correction x)] with p hp
    rintro ⟨s,_,he⟩
    exact hp.trans_eq (he ▸ top_zero s)
  have h₃ : ∀ᶠ L in atTop, ∀ w ∈ vertical (-2) '' Set.Icc (5*Real.pi/6) Real.pi,
      0 < (T L w).re := by
    apply compact_path (isCompact_Icc.image (show Continuous (vertical (-2)) by
      unfold vertical; fun_prop))
    rintro _ ⟨y,hy,rfl⟩
    have h := limit_leading hT (vertical (-2) y)
    filter_upwards [((Complex.continuous_re.tendsto _).comp h).eventually
      (eventually_gt_nhds (left_re hy))] with p hp
    exact fun _ => hp
  have h₄ := ((Complex.continuous_im.tendsto _).comp
    (limit_leading hT (vertical (-2) (5*Real.pi/6)))).eventually (eventually_gt_nhds left_im)
  filter_upwards [h₁,h₂,h₃,h₄.curry] with L h₁' h₂' h₃' h₄'
  refine ⟨?_,h₂' _ ⟨-2,by constructor <;> norm_num,rfl⟩,h₄'.self_of_nhds⟩
  intro w hw
  rcases hw with (hw|hw)|hw
  · exact h₁' _ hw
  · exact Or.inl (h₂' _ hw)
  exact Or.inr (h₃' _ hw)

end
end MayerRatios.Slit
