module

public import RankTilt.BulkLimit
public import RankTilt.Critical
public import RankTilt.Exterior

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

theorem dp : 0 < d := h.positive
theorem nd : d < n := by have := h.positive; have := h.half; omega
theorem np : 0 < n := h.dp.trans h.nd

theorem mp : 0 < m := by
  have := Nat.mul_pos h.np h.dp
  rw [h.shape] at this
  omega

theorem dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr h.dp
theorem npos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
theorem mpos : 0 < (m:ℝ) := Nat.cast_pos.mpr h.mp
theorem sp : 0 < s := by linarith [h.large]
theorem so : 1 ≤ s := by linarith [h.large]
theorem sy : s ≤ y := (Real.add_one_le_exp s).trans_eq h.ratio |>.trans' (by linarith)
theorem yo : 1 ≤ y := h.so.trans h.sy
theorem yp : 0 < y := h.sp.trans_le h.sy
theorem ylarge : 1000000 ≤ y := h.large.trans h.sy

theorem yb : y ≤ b := by
  have hd : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr h.positive
  rw [h.lower,h.upper,sparsityScale,sizeScale]
  gcongr
  · exact div_pos h.npos h.dpos
  exact div_le_self h.npos.le hd

theorem bp : 0 < b := h.yp.trans_le h.yb
theorem bo : 1 ≤ b := h.yo.trans h.yb
theorem blarge : 1000000 ≤ b := h.ylarge.trans h.yb

theorem eq : (n:ℝ)*d = 2*m := by exact_mod_cast h.shape

theorem logX : Real.log ((d:ℝ)/n) = 1-y/8 := by
  rw [h.lower,sparsityScale,Real.log_div h.dpos.ne' h.npos.ne',
    Real.log_div h.npos.ne' h.dpos.ne']
  ring

theorem invX : (d:ℝ)/n = Real.exp (1-y/8) := by
  rw [←h.logX,Real.exp_log (div_pos h.dpos h.npos)]

theorem xhalf : (d:ℝ)/n ≤ 1/2 := by
  rw [div_le_div_iff₀ h.npos (by norm_num)]
  rw [mul_comm,one_mul]
  exact_mod_cast h.half

theorem logY : Real.log y = s := by rw [←h.ratio,Real.log_exp]
theorem logN : Real.log n = b/8-1 := by rw [h.upper,sizeScale]; ring

theorem logM : 1+Real.log (m+1:ℝ) ≤ b := by
  have hd : (d:ℝ)+1 ≤ n := by exact_mod_cast h.nd
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr h.np
  have hm : (m:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith [h.eq,h.mpos]
  have hh := Real.log_le_log (by positivity) hm
  rw [Real.log_pow,h.logN,Nat.cast_ofNat] at hh
  linarith [h.bo]

theorem harmonics : harmonicTail m 0 ≤ b := by
  refine (harmonic_bound h.mp).trans ?_
  have ht := Real.log_le_log h.mpos (show (m:ℝ) ≤ m+1 by linarith)
  linarith [h.logM]

theorem logm' : Real.log m ≤ b := by
  have ht := Real.log_le_log h.mpos (show (m:ℝ) ≤ m+1 by linarith)
  linarith [h.logM]

theorem b2 : b^2 ≤ j := by rw [h.split,terminalCut,←h.upper]; exact Nat.le_ceil _
theorem j2 : (j:ℝ) ≤ b^2+1 := by
  rw [h.split,terminalCut,←h.upper]
  exact (Nat.ceil_lt_add_one (sq_nonneg b)).le

theorem small_width (hs : (d:ℝ)^2/n ≤ s) : b ≤ 4*y := by
  have hx := (div_le_iff₀ h.npos).mp hs
  have hh := Real.log_le_log (pow_pos h.dpos 2) hx
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul h.sp.ne' h.npos.ne',h.logN] at hh
  have hl := h.logX
  rw [Real.log_div h.dpos.ne' h.npos.ne',h.logN] at hl
  linarith [Real.log_le_sub_one_of_pos h.sp,h.sy,h.ylarge,h.large,
    (pow_le_pow_right₀ h.so (show 2 ≤ 100 by decide)).trans h.slow,
    sq_nonneg (s-2)]

theorem small_cut (hs : (d:ℝ)^2/n ≤ s) : k = 0 := by
  have hn := h.npos
  have hm := h.mpos
  have hd := h.dpos
  have hy := h.yp
  have hd' := (div_le_iff₀ hn).mp hs
  have hx : (d:ℝ)^6 ≤ s^3*(n:ℝ)^3 := by
    rw [show 6 = 2*3 by decide,pow_mul,←mul_pow]
    gcongr
  have hy' : s^3 ≤ (n:ℝ) := by
    have hb := h.sy.trans h.yb
    exact (pow_le_pow_left₀ h.sp.le hb 3).trans
      ((pow_le_pow_right₀ h.bo (by decide : 3 ≤ 100)).trans h.vertices)
  have hu : (m:ℝ) < (n:ℝ)^2 := by
    have := Nat.cast_lt (α:=ℝ) |>.mpr h.nd
    nlinarith [h.eq]
  rw [h.cut,initialCut]
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_lt_succ
  refine (Nat.floor_lt (by positivity)).mpr ?_
  rw [Nat.cast_one]
  rw [div_pow,←mul_div_assoc,div_lt_one (by positivity)]
  calc
    _ ≤ m*(s^3*(n:ℝ)^3) := by gcongr
    _ ≤ m*((n:ℝ)*(n:ℝ)^3) := by gcongr
    _ < n^2*((n:ℝ)*(n:ℝ)^3) := by gcongr
    _ = _ := by ring

theorem cut_bound : (k:ℝ) ≤ m*((d:ℝ)/n)^6 := by
  rw [h.cut,initialCut]
  exact Nat.floor_le (by positivity)

theorem cut_lt : k < m := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  refine h.cut_bound.trans_lt ?_
  have hh : ((d:ℝ)/n)^6 ≤ (1/2:ℝ)^6 := pow_le_pow_left₀ (by positivity) h.xhalf _
  exact mul_lt_of_lt_one_right h.mpos (by linarith)

omit h in
private theorem partial_harmonic {k m : ℕ} (hk : k < m) :
    harmonicTail m k ≤ 1 + Real.log ((m:ℝ)/(k+1:ℝ)) := by
  induction m,hk using Nat.le_induction with
  | base =>
    rw [harmonicTail,sum_Ioc_succ_top le_rfl,Nat.cast_succ,div_self (by positivity),
      Real.log_one,Ioc_self,sum_empty,zero_add,add_zero]
    exact div_le_self (by norm_num) (by simp)
  | succ m hm ih =>
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [harmonicTail,sum_Ioc_succ_top (by omega),←harmonicTail,Nat.cast_succ]
    have ht := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1:ℝ) by positivity)
    rw [Real.log_div hm'.ne' (by positivity),
      show (m:ℝ)/(m+1:ℝ) - 1 = -1/(m+1:ℝ) by field_simp; ring,neg_div] at ht
    rw [Real.log_div hm'.ne' (by positivity)] at ih
    rw [Real.log_div (by positivity) (by positivity)]
    linarith

theorem tail : harmonicTail m k ≤ y := by
  have hh := partial_harmonic h.cut_lt
  have hn := h.npos
  have hm := h.mpos
  have hd := h.dpos
  have hx : (m:ℝ)*((d:ℝ)/n)^6 < k + 1 := by rw [h.cut,initialCut]; exact Nat.lt_floor_add_one _
  have ht := Real.log_le_log (by positivity) hx.le
  rw [Real.log_mul hm.ne' (by positivity),Real.log_pow,h.logX,Nat.cast_ofNat] at ht
  rw [Real.log_div hm.ne' (by positivity)] at hh
  linarith [h.yp]

theorem Dpos : 0 < (↑(2*d*(d+1)):ℝ) := by
  have := h.dp
  positivity

theorem Dsize : (↑(2*d*(d+1)):ℝ) ≤ 4*(d:ℝ)^2 := by
  have hv : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr h.dp
  push_cast
  nlinarith

theorem Dratio : (↑(2*d*(d+1)):ℝ) / m ≤ 8*((d:ℝ)/n) := by
  have hm := h.mpos
  have hn := h.npos
  refine (div_le_div_of_nonneg_right h.Dsize hm.le).trans_eq ?_
  field_simp
  nlinarith [congrArg (fun u : ℝ => (d:ℝ)*u) h.eq]

theorem Dlog : Real.log (↑(2*d*(d+1)):ℝ) - Real.log m ≤ 9-y/8 := by
  have ha := Real.log_le_log (div_pos h.Dpos h.mpos) h.Dratio
  rw [Real.log_div h.Dpos.ne' h.mpos.ne',Real.log_mul (by norm_num)
    (div_pos h.dpos h.npos).ne',h.logX] at ha
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem pin_pos : 0 < pinFactor 200 m := by
  have := h.mpos
  unfold pinFactor
  positivity

theorem pin_ge : 1 ≤ (m:ℝ)*pinFactor 200 m := by
  have := h.mpos
  rw [pinFactor,mul_div_cancel₀ _ this.ne']
  linarith [Real.add_one_le_exp (8*200+3)]

theorem pin_le : (m:ℝ)*pinFactor 200 m ≤ y := by
  have := h.mpos
  rw [pinFactor,mul_div_cancel₀ _ this.ne',←h.ratio]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith [h.large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem slow_power (p : ℕ) (hp : p ≤ 99) : 1000000*s^p ≤ y := by
  calc
    _ ≤ s*s^p := mul_le_mul_of_nonneg_right h.large (pow_nonneg h.sp.le p)
    _ = s^(p+1) := (pow_succ' _ _).symm
    _ ≤ s^100 := pow_le_pow_right₀ h.so (by omega)
    _ ≤ _ := h.slow

theorem pin_decay : (↑(2*d*(d+1)):ℝ)*pinFactor 200 m ≤ Real.exp (-(s^12)) := by
  have hh := Real.log_le_log (mul_pos h.mpos h.pin_pos) h.pin_le
  rw [Real.log_mul h.mpos.ne' h.pin_pos.ne',h.logY] at hh
  apply (Real.log_le_iff_le_exp (mul_pos h.Dpos h.pin_pos)).mp
  rw [Real.log_mul h.Dpos.ne' h.pin_pos.ne']
  linarith [h.slow_power 12 (by decide),h.slow_power 1 (by decide),h.Dlog,h.ylarge]

theorem negligible : (↑(2*d*(d+1)):ℝ)*pinFactor 200 m*y^100 ≤ 1 := by
  have hy := h.yp
  have hs := pow_le_pow_right₀ h.so (by decide : 2 ≤ 12)
  have he := h.pin_decay
  suffices Real.exp (-(s^12))*y^100 ≤ 1 from (mul_le_mul_of_nonneg_right he (by positivity)).trans this
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,h.logY]
  norm_num
  nlinarith [h.large]

theorem pin_power (p : ℕ) (hp : p ≤ 100) :
    (↑(2*d*(d+1)):ℝ)*pinFactor 200 m*y^p ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.yo hp)
    (mul_nonneg h.Dpos.le h.pin_pos.le)).trans h.negligible

theorem Dpower (p : ℕ) (hp : p ≤ 100) : (↑(2*d*(d+1)):ℝ)*y^p ≤ m := by
  have hh := h.pin_power p hp
  apply le_of_mul_le_mul_right _ h.pin_pos
  linarith only [hh,h.pin_ge]

theorem xpower (p : ℕ) (hp : p ≤ 100) : ((d:ℝ)/n)*y^p ≤ 1 := by
  have hn := h.npos
  have hd := h.dpos
  have hh := h.Dpower p hp
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  apply le_of_mul_le_mul_right _ hd
  have hv : (d:ℝ)^2 ≤ (↑(2*d*(d+1)):ℝ) := by push_cast; nlinarith
  linarith only [h.eq,h.mpos,mul_le_mul_of_nonneg_right hv (pow_nonneg h.yp.le p),hh]

end pointData

end RankTilt
