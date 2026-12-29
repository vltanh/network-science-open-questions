module

public import RankTilt.ExtremeRate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

variable {n d m k j q : ℕ} {s y b : ℝ}

namespace pointData

variable (h : pointData n d m k j s y b)

include h

theorem small_o {p : ℕ} (hp : p ≤ 49) (hs : n ≤ d^2) : 1000000*b^p ≤ (d:ℝ) := by
  have hx : (b^50)^2 ≤ (d:ℝ)^2 := by
    rw [←pow_mul,show 50*2 =100 by decide]
    exact h.vertices.trans (by exact_mod_cast hs)
  have hv := (pow_le_pow_iff_left₀ (pow_nonneg h.bp.le 50)
    (Nat.cast_nonneg (α:=ℝ) d) (by decide : 2 ≠ 0)).mp hx
  calc
    _ ≤ b*b^p := mul_le_mul_of_nonneg_right h.blarge (pow_nonneg h.bp.le _)
    _ = b^(p+1) := (pow_succ' _ _).symm
    _ ≤ b^50 := pow_le_pow_right₀ h.bo (by omega)
    _ ≤ _ := hv

theorem large_base (hs : n ≤ d^2) : (d:ℝ) ≤ largeRate n d := by
  rw [largeRate,le_div_iff₀ h.npos]
  have hh : (n:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hs
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hh h.dpos.le

theorem large_positive : 0 < largeRate n d := div_pos (pow_pos h.dpos _) h.npos

theorem log_budget (hs : n ≤ d^2) :
    (2*b^20 + b^6 + b + 1)*s ≤ largeRate n d / 4 := by
  have hh := h.small_o (p:=21) (by decide) hs
  have hp := h.bp
  have hv : 2*b^20 + b^6 + b + 1 ≤ 5*b^20 := by
    linarith [pow_le_pow_right₀ h.bo (by decide : 6 ≤ 20),h.bo,
      show b ≤ b^20 by simpa using pow_le_pow_right₀ h.bo (by decide : 1 ≤ 20)]
  refine (mul_le_mul hv (h.sy.trans h.yb) h.sp.le (by positivity)).trans ?_
  linarith [h.large_base hs,show 0 ≤ b^21 by positivity]

theorem degree_budget (hs : n ≤ d^2) :
    2*(y^8*((d:ℝ)^2/n))*s ≤ largeRate n d / 4 := by
  have hh := h.small_o (p:=9) (by decide) hs
  have hp := h.bp
  have hy := h.yp
  have hx : 8*y^8*s ≤ (d:ℝ) := by
    calc
      _ ≤ 1000000*b^8*b :=
        mul_le_mul (mul_le_mul (by norm_num)
          (pow_le_pow_left₀ hy.le h.yb _) (by positivity) (by norm_num))
          (h.sy.trans h.yb) h.sp.le (by positivity)
      _ ≤ _ := by linarith
  rw [largeRate]
  have hn := h.npos
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (d:ℝ))]

theorem initial_budget :
    (4*(k:ℝ)+3*s*k)*s ≤ largeRate n d / 4 := by
  let x := (d:ℝ)/n
  have hn := h.npos
  have hd := h.dpos
  have hx : 0 < x := div_pos hd hn
  have hy := h.yp
  have hp := h.sp
  have hr := h.large_positive.le
  have hv : x*y ≤ 1 := by simpa [x] using h.xpower 1 (by decide)
  have ht : x^4*(2*(4+3*s)*s) ≤ 1 := by
    have hh : 2*(4+3*s)*s ≤ y^4 := by
      have h₁ : 2*(4+3*s)*s ≤ 14*y^2 := by nlinarith [h.sy,h.so]
      have h₂ := mul_le_mul_of_nonneg_right (show 14 ≤ y^2 by nlinarith [h.ylarge])
        (sq_nonneg y)
      linarith
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hx.le _)).trans ?_
    rw [←mul_pow]
    exact pow_le_one₀ (by positivity) hv
  have hk : (k:ℝ) ≤ largeRate n d * x^4 / 2 := by
    refine h.cut_bound.trans_eq ?_
    unfold largeRate x
    rw [show ((d:ℝ)/n)^6=((d:ℝ)/n)^2*((d:ℝ)/n)^4 by ring]
    field_simp
    linarith only [h.eq]
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (4+3*s)*s by positivity),
    mul_le_mul_of_nonneg_left ht hr]

theorem root_budget (hd : b^8 ≤ d) (he : bulkError n d m ≤ 1) :
    10*bulkError n d m + 10/s + b^6 + b + 1 ≤ (d:ℝ)*(1/s) := by
  have hs := h.sp
  have hb := h.bp
  have ht := (div_le_self (by norm_num : (0:ℝ) ≤ 10) h.so)
  have hu : 10*bulkError n d m + 10/s + b^6 + b + 1 ≤ 23*b^6 := by
    linarith [h.bo,show b ≤ b^6 by simpa using pow_le_pow_right₀ h.bo (by decide : 1 ≤ 6)]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hs]
  refine (mul_le_mul hu (h.sy.trans h.yb) hs.le (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right (show 23 ≤ b by linarith [h.blarge])
    (show 0 ≤ b^7 by positivity)]

theorem root_degree {c : ℝ} (hc : 0 < c) (hc' : 1/c ≤ b)
    (hx : c ≤ (d:ℝ)/Real.sqrt n) :
    b^8 ≤ d := by
  have hp := h.bp
  have hh : b^50 ≤ Real.sqrt n := by
    have hn : b^100 ≤ (Real.sqrt n)^2 := by rw [Real.sq_sqrt h.npos.le]; exact h.vertices
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : 2 ≠ 0)).mp (by rwa [←pow_mul])
  have he := (div_le_iff₀ hc).mp hc'
  have hx' := (le_div_iff₀ (Real.sqrt_pos_of_pos h.npos)).mp hx
  calc
    _ ≤ b^49 := pow_le_pow_right₀ h.bo (by decide)
    _ ≤ c*b^50 := by linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ b^49 by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh hc.le).trans hx'

end pointData

/-- Absorb the smooth, logarithmic, cutoff and normalization costs into a vanishing relative loss. -/
theorem growingErrors {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hs : n ≤ d^2) :
    2*(b^20+y^8*((d:ℝ)^2/n)) + 4*k + 3*s*k + b^6 + b + 1 ≤
      (1/s)*largeRate n d := by
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ h.sp]
  linarith only [h.initial_budget,h.degree_budget hs,h.log_budget hs,h.large_positive]

theorem rootSequences {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c)) :
    Tendsto (fun i => (d i:ℝ)^2/n i) atTop (𝓝 (c^2)) ∧
    Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) ∧
    Tendsto (fun i => (d i:ℝ)^3/(n i:ℝ)^2) atTop (𝓝 0) := by
  have hn' : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hh : Tendsto (fun i => (d i:ℝ)^2/n i) atTop (𝓝 (c^2)) := by
    refine (hx.pow 2).congr' (.of_forall fun i => ?_)
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have ht := hx.mul (Real.tendsto_sqrt_atTop.comp hn').inv_tendsto_atTop
  rw [mul_zero] at ht
  have hu : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) := by
    refine ht.congr' (.of_forall fun i => ?_)
    simp only [Function.comp_def,Pi.inv_apply,←div_eq_mul_inv,div_div,←sq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨hh,hu,?_⟩
  have hv := hu.mul hh
  rw [zero_mul] at hv
  exact hv.congr' (.of_forall fun _ => by ring)

private theorem size_error_limit {n d : ℕ → ℕ} {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun i => (d i:ℝ)^2/n i) atTop (𝓝 (c^2))) (hs : Tendsto s atTop atTop) :
    Tendsto (fun i => sizeError (n i) (d i) (s i) c) atTop (𝓝 0) := by
  have hh := hd.log (pow_ne_zero 2 hc.ne')
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  simpa only [sizeError,sub_self,abs_zero,mul_zero,add_zero,Pi.inv_apply,
    ←div_eq_mul_inv] using (hh.sub_const (2*Real.log c)).abs.add (hs.inv_tendsto_atTop.const_mul 100)

/-- All finite rate estimates apply along sequences approaching a positive square-root multiplier. -/
theorem rootApproach (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      let y := sparsityScale (n i) (d i)
      let b := sizeScale (n i)
      let s := Real.log y
      pointData (n i) (d i) (m i) 0 (terminalCut (n i)) s y b ∧
      2 ≤ d i ∧ b^8 ≤ d i ∧ (d i:ℝ)^2/n i ≤ s ∧
      200*((d i:ℝ)-1)^2 * harmonicTail (m i) 0 ≤ m i ∧
      bulkError (n i) (d i) (m i) ≤ 1 ∧ sizeError (n i) (d i) s c ≤ 1 ∧
      degreeCut c*sizeError (n i) (d i) s c + 1/s ≤ ε := by
  intro ε hε
  obtain ⟨h₁,h₂,h₃⟩ := rootSequences hn hx
  obtain ⟨hs,hp⟩ := pointScales n d m hn hd h₂
  obtain ⟨ha,hb⟩ := bulkLimit n d m hn hd h₃
  have hz := size_error_limit hc h₁ hs
  have he := (hz.const_mul (degreeCut c)).add hs.inv_tendsto_atTop
  rw [mul_zero,add_zero] at he
  filter_upwards [hp,ha,hb.eventually_lt_const zero_lt_one,hz.eventually_lt_const zero_lt_one,
    he.eventually_lt_const hε,h₁.eventually_lt_const (show c^2 < c^2+1 by linarith),
    hs.eventually_ge_atTop (c^2+1),hs.eventually_ge_atTop (1/(c/2)),
    hx.eventually_const_lt (show c/2 < c by linarith)]
    with i hi har hei hzi hεi hqi hsi hsi' hxi
  have hh := hqi.le.trans hsi
  have ht := hi.root_degree (show 0 < c/2 by positivity)
    (hsi'.trans (hi.sy.trans hi.yb)) hxi.le
  have hu : 2 ≤ d i := by
    have hh' : sizeScale (n i) ≤ sizeScale (n i)^8 := by
      simpa using pow_le_pow_right₀ hi.bo (by decide : 1 ≤ 8)
    have h' : 2 ≤ (d i:ℝ) := by linarith [hi.blarge]
    exact_mod_cast h'
  refine ⟨?_,hu,ht,hh,har.2,hei.le,hzi.le,?_⟩
  · have hk := hi.small_cut hh
    rw [hk] at hi
    exact hi
  simpa only [Pi.inv_apply,one_div] using hεi.le

end RankTilt
