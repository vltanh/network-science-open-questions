module

public import RankTilt.BulkError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

theorem harmonic_bound {m : ℕ} (hm : 0 < m) :
    harmonicTail m 0 ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [harmonicTail]
  | succ m hm ih =>
    have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    rw [harmonicTail,sum_Ioc_succ_top (Nat.zero_le _),←harmonicTail,
      Nat.cast_succ]
    have ht := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1:ℝ) by positivity)
    rw [Real.log_div h₀.ne' (by positivity),
      show (m:ℝ)/(m+1:ℝ) - 1 = -1/(m+1:ℝ) by field_simp; ring,neg_div] at ht
    linarith

private theorem size_top {n d m : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (he : n*d = 2*m) {C : ℝ} (hc : C ≤ n) (hs : (d:ℝ)^3/(n:ℝ)^2 ≤ C) :
    d ≤ n ∧ 0 < m ∧ m ≤ n^2 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ := (div_le_iff₀ (by positivity)).mp (hs.trans hc)
  rw [← pow_succ'] at h₁
  have h₂ : (d:ℝ) ≤ n := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 3 ≠ 0)).mp h₁
  have h₃ : d ≤ n := by exact_mod_cast h₂
  refine ⟨h₃,?_⟩
  have h₄ := Nat.mul_le_mul_left n h₃
  have h₅ : 0 < n*d := Nat.mul_pos hn (by omega)
  constructor <;> nlinarith

theorem harmonic_loss {n d m : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (he : n*d = 2*m) {C : ℝ} (hc : C ≤ n) (hs : (d:ℝ)^3/(n:ℝ)^2 ≤ C)
    (hl : 1 ≤ Real.log n) :
    ((d:ℝ)/n*(1+harmonicTail m 0^2))^3 ≤
      1000*C*(Real.log n ^ 6 / (n:ℝ)) := by
  obtain ⟨_,hm,hm'⟩ := size_top hn hd he hc hs
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm'
  have ht := Real.log_le_log hm₀ hm₁
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  have hg : 0 ≤ harmonicTail m 0 := sum_nonneg fun _ _ => by positivity
  have hu : harmonicTail m 0 ≤ 3*Real.log n := by linarith [harmonic_bound hm]
  have hp : 1+harmonicTail m 0^2 ≤ 10*(Real.log n)^2 := by
    nlinarith [pow_le_pow_left₀ hg hu 2]
  calc
    _ ≤ ((d:ℝ)/n * (10*(Real.log n)^2))^3 := by gcongr
    _ = 1000*((d:ℝ)^3/(n:ℝ)^2)*(Real.log n ^ 6/(n:ℝ)) := by ring
    _ ≤ _ := by gcongr

private theorem small_factor (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k) (C : ℝ)
    (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C) :
    Tendsto (fun k => (d k:ℝ)/n k*(1+harmonicTail (m k) 0 ^ 2)) atTop (𝓝 0) := by
  have hn' : Tendsto (fun k => (n k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have ha : Tendsto (fun x : ℝ => Real.log x ^ 6 / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ)
      (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast,Real.rpow_one] using h
  have hb : Tendsto (fun k => 1000*C*(Real.log (n k)^6 / (n k:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (ha.comp hn').const_mul (1000*C)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hn.eventually_ge_atTop 1,hn'.eventually_ge_atTop C,
    (Real.tendsto_log_atTop.comp hn').eventually_ge_atTop 1,hd,hs,
    hb.eventually_lt_const (show 0 < ε^3 by positivity)] with k hn₁ hc hl hd' hs' hx
  have h := harmonic_loss hn₁ hd'.1 hd'.2 hc hs' hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (pow_lt_pow_iff_left₀ (by positivity) hε.le (by decide : 3 ≠ 0)).mp (h.trans_lt hx)

private theorem condition_of_loss {n d m : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (he : n*d = 2*m) (hl : (d:ℝ)/n*(1+harmonicTail m 0 ^ 2) < 1/400) :
    2*d ≤ n ∧ 200*((d:ℝ)-1)^2 * harmonicTail m 0 ≤ m := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hT : 0 ≤ harmonicTail m 0 := sum_nonneg fun _ _ => by positivity
  have h₁ : (d:ℝ)/n ≤ 1/400 :=
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans hl.le
  have h₂ : (d:ℝ)/n*harmonicTail m 0 ≤ 1/400 :=
    (mul_le_mul_of_nonneg_left (by nlinarith : harmonicTail m 0 ≤ 1+harmonicTail m 0 ^ 2)
      (by positivity)).trans hl.le
  field_simp at h₁ h₂
  have h₃ : (2:ℝ)*d ≤ n := by linarith
  refine ⟨by exact_mod_cast h₃,?_⟩
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d (α:=ℝ))
  nlinarith [mul_le_mul_of_nonneg_right (show (d-1:ℝ)^2 ≤ (d:ℝ)^2 by nlinarith) hT]

/-- Uniform control of the error through the degree scale where the cubic term stays bounded. -/
theorem bulkAtScale (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k) (C : ℝ)
    (hs : ∀ᶠ k in atTop, (d k:ℝ)^3/(n k:ℝ)^2 ≤ C) :
    (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧
    ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      bulkError (n k) (d k) (m k) ≤
        1000000000000000000*(1+C)*((d k:ℝ)^3/(n k:ℝ)^2)+ε := by
  have h₀ := small_factor n d m hn hd C hs
  constructor
  · filter_upwards [hn.eventually_ge_atTop 1,hd,
      h₀.eventually_lt_const (by norm_num : (0:ℝ) < 1/400)] with k hn' h h'
    exact condition_of_loss hn' h.1 h.2 h'
  intro ε hε
  have h₁ := h₀.const_mul (1000000000000000000:ℝ)
  rw [mul_zero] at h₁
  filter_upwards [hs,h₁.eventually_lt_const hε] with k hs' h₂
  have h₃ : 0 ≤ (d k:ℝ)^3/(n k:ℝ)^2 := by positivity
  unfold bulkError
  dsimp only at *
  linarith only [h₂,mul_le_mul_of_nonneg_left hs' h₃]

/-- The explicit error vanishes below the critical degree scale for the bulk estimate. -/
theorem bulkLimit (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, 1 ≤ d k ∧ n k*d k = 2*m k)
    (hs : Tendsto (fun k => (d k:ℝ)^3/(n k:ℝ)^2) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, 2*d k ≤ n k ∧
      200*((d k:ℝ)-1)^2 * harmonicTail (m k) 0 ≤ m k) ∧
    Tendsto (fun k => bulkError (n k) (d k) (m k)) atTop (𝓝 0) := by
  have h₀ := hs.eventually_lt_const zero_lt_one
  have h₁ := small_factor n d m hn hd 1 (h₀.mono fun _ hk => hk.le)
  refine ⟨(bulkAtScale n d m hn hd 1 (h₀.mono fun _ hk => hk.le)).1,?_⟩
  have h₂ := (h₁.add (hs.mul (hs.const_add 1))).const_mul (1000000000000000000:ℝ)
  simpa only [bulkError,zero_mul,add_zero,mul_zero] using h₂

end RankTilt
