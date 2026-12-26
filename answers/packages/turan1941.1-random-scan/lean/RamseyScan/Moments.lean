module

public import RamseyScan.Bounds

public section

namespace RamseyScan

open Filter Real

theorem integral_tail (σ T P : ℝ) (hs : 0 < σ) :
    (∫ t in T..P, exp ((-σ/2)*t)) ≤ (2/σ)*exp (-σ*T/2) := by
  rw [intervalIntegral.integral_comp_mul_left exp (by linarith : -σ/2 ≠ 0),
    integral_exp,smul_eq_mul,show (-σ/2)*T = -σ*T/2 by ring,
    show (-σ/2)⁻¹ = -(2/σ) by field_simp]
  have hn := mul_nonneg (show 0 ≤ 2/σ by positivity) (exp_pos ((-σ/2)*P)).le
  linarith

theorem next_first {D σ ξ T Q v : ℝ} (k : ℕ) (p : ℝ × ℝ)
    (hd : 0 < D) (hs : 0 < σ) (ht : 0 < T) (hq : 0 < Q) (hv : 0 < v)
    (hv₁ : v ≤ σ/2) (hv₂ : Q*v ≤ ξ/2) (hp : p.2 ≤ v) :
    (next D σ ξ T Q k p).1 ≤
      (4*D/σ)*exp (-σ*T/2) + 2*D*Q*k*exp (-ξ*k/2) := by
  let P := T + Q*k
  have hPT : T ≤ P := by dsimp [P]; exact le_add_of_nonneg_right (by positivity)
  let g (t : ℝ) := (exp (-σ*t)+exp (-ξ*k))*exp ((t-T)*p.2)
  let f (t : ℝ) := exp ((-σ/2)*t)
  have le : ∀ t ∈ Set.Icc T P, g t ≤ f t + exp (-ξ*k/2) := by
    intro t h
    have h₁ := h.1
    have h₂ := h.2
    have h₃ := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h₁)
    have ht0 : 0 ≤ t := ht.le.trans h₁
    have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    dsimp only [g,f]
    rw [add_mul,← exp_add,← exp_add]
    apply add_le_add <;> apply exp_le_exp.mpr
    · nlinarith [mul_le_mul_of_nonneg_left hv₁ ht0]
    · dsimp [P] at h₂
      nlinarith [mul_le_mul_of_nonneg_right hv₂ hk0,
        mul_le_mul_of_nonneg_right h₂ hv.le]
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hb := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hPT
    (hg.intervalIntegrable T P)
    ((hf.add (continuous_const (y := exp (-ξ*k/2)))).intervalIntegrable T P) le
  simp only [Pi.add_apply] at hb
  rw [intervalIntegral.integral_add (hf.intervalIntegrable T P)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hb
  have hh : (∫ t in T..P, g t) ≤
      (2/σ)*exp (-σ*T/2)+(P-T)*exp (-ξ*k/2) :=
    hb.trans (add_le_add (integral_tail σ T P hs) le_rfl)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*D)).trans
    (by dsimp [P]; ring_nf; exact le_rfl)

theorem moment_bound (D σ ξ T Q u v : ℝ) (k j : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (_hx : 0 < ξ) (ht : 0 < T)
    (hq : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (hv₁ : v ≤ σ/2) (hv₂ : Q*v ≤ ξ/2)
    (hu' : (4*D/σ)*exp (-σ*T/2) + 2*D*Q*k*exp (-ξ*k/2) ≤ u)
    (hv' : 2*D*(exp u-1+exp (-ξ*k)) ≤ v) :
    (series D σ ξ T Q k j).1 ≤ u ∧ (series D σ ξ T Q k j).2 ≤ v := by
  induction j with
  | zero => exact ⟨hu.le,hv.le⟩
  | succ j ih =>
    rw [series,Function.iterate_succ_apply']
    refine ⟨(next_first k _ hd hs ht hq hv hv₁ hv₂ ih.2).trans hu',?_⟩
    apply le_trans _ hv'
    exact mul_le_mul_of_nonneg_left (add_le_add
      (sub_le_sub (exp_le_exp.mpr ih.1) le_rfl) le_rfl) (by positivity)

theorem exp_small (a : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => exp (-a * k)) atTop (nhds 0) := by
  have h : Tendsto (fun k : ℕ => a * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  simpa only [Function.comp_def,neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp h

theorem linear_small (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => b * k * exp (-a * k)) atTop (nhds 0) := by
  have h : Tendsto (fun k : ℕ => a * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h' := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).const_mul (b/a)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with k
  simp only [Function.comp_def,pow_one,neg_mul]
  field_simp

theorem root_majorant {D σ ξ T Q u v : ℝ} {k H : ℕ}
    (hs : 0 < σ) (ht : 0 < T) (hq : 0 < Q)
    (hv₁ : v ≤ σ/2) (hv₂ : v ≤ 1)
    (hr : (series D σ ξ T Q k (2*(H*k))).1 ≤ u)
    (hb : (series D σ ξ T Q k (2*(H*k))).2 ≤ v) :
    exp (2*k) * rootTerms D σ ξ T Q k (H*k) ≤
      exp (-(σ*Q/2-2)*k) +
      (2*exp (2*T)*(1+exp u))*exp (-(H*Real.log 2-2-3*Q)*k) := by
  let p := series D σ ξ T Q k (2*(H*k))
  change p.1 ≤ u at hr
  change p.2 ≤ v at hb
  have hQ : 0 ≤ Q*(k:ℝ) := by positivity
  have e₁ := mul_le_mul_of_nonneg_left (hb.trans hv₁) hQ
  have e₂ := mul_le_mul_of_nonneg_left (hb.trans hv₂) hQ
  have e₃ : 1 ≤ exp (Q*k) := one_le_exp hQ
  have bound : exp (Q*k*p.2)+exp p.1 ≤ exp (Q*k)*(1+exp u) := by
    rw [mul_add,mul_one]
    apply add_le_add (exp_le_exp.mpr (by linarith))
    exact (exp_le_exp.mpr hr).trans (le_mul_of_one_le_left (exp_pos _).le e₃)
  unfold rootTerms
  dsimp only
  rw [mul_add]
  apply add_le_add
  · rw [← exp_add,← exp_add,exp_le_exp]
    change 2*k + (-σ*(T+Q*k)+Q*k*p.2) ≤ _
    nlinarith
  · apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bound (by positivity :
        0 ≤ (2/(2:ℝ)^(H*k))*exp (2*(T+Q*k)))) (exp_pos _).le).trans
    have pow : (2:ℝ)^(H*k) = exp (((H:ℝ)*k)*Real.log 2) := by
      rw [← Nat.cast_mul,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
    rw [pow,div_eq_mul_inv,← exp_neg]
    apply le_of_eq
    have ex : exp (2*k) * exp (-((H:ℝ)*k*Real.log 2)) * exp (2*(T+Q*k)) * exp (Q*k)
        = exp (2*T) * exp (-(H*Real.log 2-2-3*Q)*k) := by
      simp only [← exp_add]
      congr 1
      ring
    linear_combination 2*(1+exp u)*ex

theorem root_decay (D σ ξ Q : ℝ) (H : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (hx : 0 < ξ) (hq : 0 < Q)
    (hq' : 2 < σ*Q/2) (hh : 2+3*Q < H * Real.log 2) :
    ∃ T > (0:ℝ), Tendsto (fun k : ℕ =>
      exp (2*k) * rootTerms D σ ξ T Q k (H*k)) atTop (nhds 0) := by
  let v := min (σ/2) (min (ξ/2/Q) 1)
  have hv : 0 < v := by dsimp [v]; positivity
  have hv₁ : v ≤ σ/2 := min_le_left _ _
  have hv₂ : Q*v ≤ ξ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hv₃ : v ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let u := Real.log (1+v/(8*D))
  have hu1 : 1 < 1+v/(8*D) := lt_add_of_pos_right _ (by positivity)
  have hu : 0 < u := Real.log_pos hu1
  have hux : 2*D*(exp u - 1) = v/4 := by
    rw [show exp u = _ from exp_log ((by norm_num : (0:ℝ)<1).trans hu1)]
    field_simp
    ring
  have t₀ := (exp_small (σ/2) (by positivity)).const_mul (4*D/σ)
  rw [mul_zero] at t₀
  obtain ⟨b,hb,ht₁⟩ := ((eventually_gt_atTop 0).and
    (t₀.eventually_lt_const (show 0 < u/2 by positivity))).exists
  let T : ℝ := b
  have ht : 0 < T := Nat.cast_pos.mpr hb
  have ht₂ : 4*D/σ*exp (-σ*T/2) < u/2 := by
    simpa only [show -σ*T/2 = -(σ/2)*T by ring,T] using ht₁
  have ta := linear_small (ξ/2) (2*D*Q) (by positivity)
  have tb := (exp_small ξ hx).const_mul (2*D)
  rw [mul_zero] at tb
  have tend₁ := exp_small (σ*Q/2-2) (by linarith)
  have tend₂ := (exp_small (H*Real.log 2-2-3*Q) (by linarith)).const_mul
    (2*exp (2*T)*(1+exp u))
  rw [mul_zero] at tend₂
  have tend := tend₁.add tend₂
  rw [add_zero] at tend
  refine ⟨T,ht,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tend ?_ ?_⟩
  · filter_upwards with k
    dsimp only [rootTerms]
    positivity
  · filter_upwards [ta.eventually_lt_const (show 0 < u/2 by positivity),
      tb.eventually_lt_const (show 0 < v/2 by positivity)] with k h₁ h₂
    have hua : 4*D/σ*exp (-σ*T/2)+2*D*Q*k*exp (-ξ*k/2) ≤ u := by
      rw [show -ξ*k/2 = -(ξ/2)*(k:ℝ) by ring]
      linarith
    have hva : 2*D*(exp u-1+exp (-ξ*k)) ≤ v := by linarith
    have small := moment_bound D σ ξ T Q u v k (2*(H*k))
      hd hs hx ht hq hu hv hv₁ hv₂ hua hva
    exact root_majorant hs ht hq hv₁ hv₃ small.1 small.2

end RamseyScan
