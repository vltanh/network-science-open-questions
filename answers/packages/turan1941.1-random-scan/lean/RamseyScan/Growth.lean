module

public import RamseyScan.Lower

public section

namespace RamseyScan

open Filter Real

theorem log_scales :
    Tendsto log₂ atTop atTop ∧ Tendsto log₃ atTop atTop ∧
    Tendsto log₄ atTop atTop := by
  have l₁ : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l₂ : Tendsto log₂ atTop atTop := tendsto_log_atTop.comp l₁
  have l₃ : Tendsto log₃ atTop atTop := tendsto_log_atTop.comp l₂
  exact ⟨l₂,l₃,tendsto_log_atTop.comp l₃⟩

theorem growth_limits :
    Tendsto loadRate atTop atTop ∧
    Tendsto (fun k => Real.log (loadRate k) - log₄ k) atTop (nhds 0) ∧
    Tendsto (fun k => gCut k / log₂ k) atTop (nhds 0) := by
  obtain ⟨l₂,l₃,l₄⟩ := log_scales
  have ratio : Tendsto (fun k => loadRate k / log₃ k) atTop (nhds 1) := by
    have t := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
    have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp l₄).const_mul 3
    have r := t.sub s
    rw [mul_zero,sub_zero] at r
    apply r.congr'
    filter_upwards [l₃.eventually (eventually_gt_atTop 0)] with k hk
    simp only [Function.comp_def,pow_one,exp_neg,loadRate,log₄,exp_log hk]
    field_simp
  have ly : Tendsto loadRate atTop atTop := by
    apply (ratio.pos_mul_atTop (by norm_num) l₃).congr'
    filter_upwards [l₃.eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_cancel₀ _ hk.ne'
  refine ⟨ly,?_,?_⟩
  · have l := ratio.log (by norm_num)
    rw [log_one] at l
    apply l.congr'
    filter_upwards [l₃.eventually (eventually_gt_atTop 0),
      ly.eventually (eventually_gt_atTop 0)] with k h₃ hy
    exact Real.log_div hy.ne' h₃.ne'
  · have t := (ratio.add (l₃.const_div_atTop 1)).const_mul 256
    have v := (t.div_atTop l₃).div_atTop l₃
    apply v.congr'
    filter_upwards [l₂.eventually (eventually_gt_atTop 0),
      l₃.eventually (eventually_gt_atTop 0)] with k h₂ h₃
    have eq : scale k = log₂ k / log₃ k ^ 3 := by
      unfold scale loadRate
      rw [exp_sub,show 3 * log₄ k = (↑(3:ℕ) : ℝ)*log₄ k by norm_num,exp_natCast_mul,
        show exp (log₄ k) = _ from exp_log h₃,show exp (log₃ k) = _ from exp_log h₂]
    rw [gCut,eq]
    field_simp


theorem growth_conditions :
    ∀ᶠ k : ℕ in atTop, 0 < loadRate k ∧
      1000000 * (loadRate k + 1) ≤ scale k ∧ scale k^20 ≤ (k:ℝ) := by
  have ly := growth_limits.1
  have l : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have s := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    tendsto_exp_neg_atTop_nhds_zero).comp ly
  rw [add_zero] at s
  have b := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp l
  obtain ⟨l₂,_,l₄⟩ := log_scales
  filter_upwards [ly.eventually (eventually_gt_atTop 0),
    l₂.eventually (eventually_gt_atTop 0),l₄.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    s.eventually_lt_const (show (0:ℝ) < 1/1000000 by norm_num),
    b.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with k hy h₂ h₄ hl hk hs hb
  refine ⟨hy,?_,?_⟩
  · simp only [Function.comp_def,pow_one,exp_neg] at hs
    unfold scale
    field_simp at hs
    linarith
  · have hp : 0 < (k:ℝ) := by positivity
    simp only [Function.comp_def,exp_neg,exp_log hp] at hb
    have hw : scale k ≤ Real.log k := by
      rw [scale,← le_log_iff_exp_le hl]
      change log₃ k - 3*log₄ k ≤ log₂ k
      have h₃ : log₃ k ≤ log₂ k - 1 := log_le_sub_one_of_pos h₂
      linarith
    have pos : 0 < scale k := exp_pos _
    field_simp at hb
    exact (pow_le_pow_left₀ pos.le hw _).trans hb.le

theorem small_exp (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    exp u ≤ 1 + 2*u := by
  apply (exp_bound_div_one_sub_of_interval hu (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem exp_quadratic (x : ℝ) (hx : 0 < x) : exp (-x) ≤ 2/x^2 := by
  have h := pow_div_factorial_le_exp x hx.le 2
  rw [Nat.factorial_two,Nat.cast_ofNat] at h
  rw [exp_neg]
  field_simp
  linarith


theorem tail_estimates {Y W k : ℝ} (hy : 0 < Y)
    (hw : 1000000 * (Y+1) ≤ W) (hk : W^20 ≤ k) :
    2*(10*(Y+1))*(64*W)*k*exp (-(1/W^4)*k/2) ≤ (1/W^7)/2 ∧
    2*(10*(Y+1))*(exp (1/W^7)-1+exp (-(1/W^4)*k)) ≤ 1/W^6 := by
  have hw' : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  constructor
  · have he := exp_quadratic (k/(2*W^4)) (by positivity)
    rw [show -(1/W^4)*k/2 = -(k/(2*W^4)) by ring]
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ 2*(10*(Y+1))*(64*W)*k)).trans ?_
    have bound : 20480*(Y+1)*W^16 ≤ k := calc
      _ ≤ W * W^16 := by gcongr; linarith
      _ = W^17 := by ring
      _ ≤ W^20 := pow_le_pow_right₀ hw' (by norm_num)
      _ ≤ k := hk
    field_simp
    linarith only [bound]
  · have h₁ : exp (-(1/W^4)*k) ≤ 1/W^7 := by
      rw [neg_mul,exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (show W^7 ≤ exp (1/W^4*k) from by
        apply le_trans _ (add_one_le_exp _)
        have h₃ : W^11 ≤ k := (pow_le_pow_right₀ hw' (by norm_num : 11 ≤ 20)).trans hk
        have h₄ : W^7 ≤ 1/W^4*k := by field_simp; exact h₃
        linarith)
    have h₂ := small_exp (1/W^7) (by positivity) (by
      field_simp
      linarith [le_self_pow₀ hw' (by norm_num : 7 ≠ 0)])
    have h₃ : exp (1/W^7)-1+exp (-(1/W^4)*k) ≤ 3*(1/W^7) := by linarith
    apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*(10*(Y+1)))).trans
    field_simp
    linarith


theorem cut_estimate {Y W : ℝ} (hy : 0 < Y)
    (hw : 1000000 * (Y+1) ≤ W) (h : W = exp Y) :
    (4*(10*(Y+1))/(1/(8*W)))*exp (-(1/(8*W))*(256*(Y+1)*W)/2)
      ≤ (1/W^7)/2 := by
  have hw' : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have he : exp (-(1/(8*W))*(256*(Y+1)*W)/2) ≤ 1/W^16 := by
    rw [show W^16 = exp ((↑(16:ℕ):ℝ)*Y) by rw [exp_natCast_mul,h],one_div (exp _),← exp_neg,
      exp_le_exp]
    norm_num
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 4*(10*(Y+1))/(1/(8*W)))).trans
  field_simp
  linarith [le_self_pow₀ hw' (by norm_num : 8 ≠ 0)]

theorem growth_majorant {Y W : ℝ} {k H : ℕ} (hy : 0 < Y)
    (hw : 1000000 * (Y+1) ≤ W) (hk : W^20 ≤ (k:ℝ))
    (h : W = exp Y) (hh : 512*W ≤ (H:ℝ)) :
    exp (2*k) * rootTerms (10*(Y+1)) (1/(8*W)) (1/W^4)
      (256*(Y+1)*W) (64*W) k (H*k) ≤ 7 * exp (-2*k) := by
  have hw' : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hv₁ : 1/W^6 ≤ 1/(8*W)/2 := by
    field_simp
    linarith [le_self_pow₀ hw' (by norm_num : 5 ≠ 0)]
  have hv₂ : 64*W*(1/W^6) ≤ (1/W^4)/2 := by field_simp; linarith
  have hv₃ : 1/W^6 ≤ 1 := by
    field_simp
    linarith [le_self_pow₀ hw' (by norm_num : 6 ≠ 0)]
  obtain ⟨h₁,h₂⟩ := tail_estimates hy hw hk
  have h₃ := cut_estimate hy hw h
  have moment := moment_bound (10*(Y+1)) (1/(8*W)) (1/W^4)
    (256*(Y+1)*W) (64*W) (1/W^7) (1/W^6) k (2*(H*k)) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hv₁ hv₂ (by linarith only [h₁,h₃]) h₂
  have ht : 0 < 256*(Y+1)*W := by positivity
  have hq : 0 < 64*W := by positivity
  have hs : 0 < 1/(8*W) := by positivity
  apply (root_majorant hs ht hq hv₁ hv₃ moment.1 moment.2).trans
  have hsmall : 1/W^7 ≤ 1/2 := by
    field_simp
    linarith [le_self_pow₀ hw' (by norm_num : 7 ≠ 0)]
  have hu : exp (1/W^7) ≤ 2 := by
    linarith [small_exp (1/W^7) (by positivity) hsmall]
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    apply (le_log_iff_exp_le (by norm_num)).mpr
    linarith [small_exp (1/2) (by norm_num) le_rfl]
  have hx : 3 ≤ H*Real.log 2-2-3*(64*W) := by
    have hp' : 0 ≤ (H:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl hp']
  have htime : 2*(256*(Y+1)*W) ≤ (k:ℝ) := by
    have hj := (pow_le_pow_right₀ hw' (by norm_num : 2 ≤ 20)).trans hk
    nlinarith [mul_le_mul_of_nonneg_right hw hp.le]
  have hex : exp (2*(256*(Y+1)*W)) * exp (-(H*Real.log 2-2-3*(64*W))*k)
      ≤ exp (-2*k) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hx hk'.le]
  have hwq : 1/(8*W)*(64*W)/2-2 = 2 := by field_simp; ring
  rw [hwq]
  have up := mul_le_mul (show 2*(1+exp (1/W^7)) ≤ 6 by linarith) hex
    (by positivity) (by norm_num)
  linarith only [up]


theorem growth_decay : Tendsto gTerms atTop (nhds 0) := by
  have dec := (exp_small 2 (by norm_num)).const_mul 7
  rw [mul_zero] at dec
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dec ?_ ?_
  · filter_upwards with k
    dsimp only [gTerms,rootTerms]
    positivity
  · filter_upwards [growth_conditions] with k h
    obtain ⟨hy,hw,hk⟩ := h
    exact growth_majorant hy hw hk rfl (Nat.le_ceil _)

theorem growth_feasible :
    ∀ᶠ k : ℕ in atTop, 2 ≤ gH k*k ∧ 0 < gCut k / pairCount k ∧
    0 < 64*scale k*k / pairCount k ∧
    gCut k / pairCount k + 64*scale k*k / pairCount k < 1 := by
  filter_upwards [growth_conditions,eventually_ge_atTop 2] with k h hk
  obtain ⟨hy,hw,hk'⟩ := h
  have hw' : 1 ≤ scale k := by linarith
  have hp : 0 < scale k := exp_pos _
  have pos : 0 < gH k := Nat.ceil_pos.mpr (by positivity)
  have h₁ := (pow_le_pow_right₀ hw' (by norm_num : 2 ≤ 20)).trans hk'
  have h₂ : 2*gCut k ≤ (k:ℝ) := by
    unfold gCut
    nlinarith [mul_le_mul_of_nonneg_right hw hp.le]
  have h₃ : 2+128*scale k < (k:ℝ) := by nlinarith
  have h₄ : 0 < (k:ℝ) := by linarith
  have h₅ : 0 < gCut k := by unfold gCut; positivity
  have less : gCut k + 64*scale k*k < pairCount k := by
    unfold pairCount
    nlinarith [mul_lt_mul_of_pos_right h₃ h₄]
  have hpc : 0 < pairCount k := lt_trans (by positivity) less
  refine ⟨hk.trans (Nat.le_mul_of_pos_left _ pos),by positivity,by positivity,?_⟩
  rwa [← add_div,div_lt_iff₀ hpc,one_mul]

theorem growing_bound (a : ℕ) (hen : GrowthEnumeration a) :
    ∀ᶠ k : ℕ in atTop, Avoids (gSize a k) k a := by
  obtain ⟨L₀,L,r,δ,hδ,havg⟩ := hen
  have hlim := hδ.add growth_decay
  rw [add_zero] at hlim
  filter_upwards [havg,valid_parameters a zero_lt_one zero_lt_one,growth_feasible,
    hlim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with k h₁ h₂ h₃ h₄
  exact finite_bound _ _ _ _ _ _ _ _ _ _ h₃.1 h₂.1 h₂.2.1 h₃.2.1 h₃.2.2.1
    h₃.2.2.2 (h₁.trans_lt h₄)

theorem growing_offset (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : GrowthEnumeration a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, log₄ k + offset a - ε <
      exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) - k - Real.log k/2 := by
  filter_upwards [growing_bound a hen,
    growth_limits.2.1.eventually_const_lt (neg_lt_zero.mpr he)] with k hk hl
  let z := (2:ℝ)^(((k:ℝ)+a/2)/2)
  let C := Real.log (loadRate k) + offset a
  have hlt : Real.sqrt 2 / exp 1 * z * ((k:ℝ)+Real.log k/2+C) < R k := by
    by_contra! h
    exact hR k (hk.restrict (Nat.le_floor h))
  have hz : 0 < z := by dsimp [z]; positivity
  have hnorm : (k:ℝ)+Real.log k/2+C < exp 1 * R k / (Real.sqrt 2*z) := by
    rw [lt_div_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_left hlt (exp_pos 1)
    field_simp at h
    linarith
  dsimp only [C,z] at hnorm
  linarith

end RamseyScan
