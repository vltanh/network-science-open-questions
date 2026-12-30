module

public import MayerRatios.DiffDefs
public import MayerRatios.QuantWindow

@[expose] public section

namespace MayerRatios.Difference

open Filter Topology
noncomputable section

namespace Window

variable {n J l : ℕ} {h L v : ℝ}

lemma scale_lower (hn : 1 ≤ n) :
    2048 * Real.log (n+1:ℝ)^2 ≤ scale n ^ 2 * n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [scale,mul_pow,div_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg (Real.log (n+1:ℝ)))]

lemma logarithm (hh : 0 < h) (hu : h ≤ 1) : h/2 ≤ Real.log (1+h) := by
  have hp : 0 < 1+h := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hu hh.le]

lemma geometric (hh : 0 < h) (hu : h ≤ 1) (hd : 2048 * L^2 ≤ h^2*n)
    (hj : h*n/2 ≤ J) :
    ((1+h)^J)⁻¹ ≤ Real.exp (-512*L^2) := by
  have hp : 0 < 1+h := by positivity
  have ht := mul_le_mul hj (logarithm hh hu) (by positivity) (Nat.cast_nonneg _)
  rw [← Real.exp_log (pow_pos hp J),← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
  linarith only [ht,hd]

lemma rare (hh : 0 < h) (hu : h ≤ 1/524288) (hd : 2048 * L^2 ≤ h^2*n) :
    Real.exp (-(1/524288))^n ≤ Real.exp (-512*L^2) := by
  have he : h^2 ≤ 1/524288 := (pow_le_of_le_one hh.le (by linarith) (by decide : 2 ≠ 0)).trans hu
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith only [hd,sq_nonneg L,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

lemma comparison (hL : 0 ≤ L) (hl : (l:ℝ) ≤ L) (hh : Real.exp (-L) ≤ h)
    (hv : 0 < v) (hc : -44*L^2 ≤ Real.log v) :
    Real.exp (-512*L^2) ≤ v*h^l := by
  have hd := (Real.le_log_iff_exp_le hv).mp hc
  refine le_trans ?_ (mul_le_mul hd (pow_le_pow_left₀ (Real.exp_pos _).le hh l)
    (by positivity) hv.le)
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [sq_nonneg L,mul_le_mul_of_nonneg_right hl hL]

end Window

/-- A logarithmic window makes the exceptional terms negligible relative to the coefficient. -/
theorem schedule (l : ℕ) :
    ∀ᶠ n in atTop,
      let h := scale n
      1 ≤ n ∧ 1 ≤ Real.log (n+1:ℝ) ∧ 0 < h ∧ h ≤ 1/524288 ∧
      1 ≤ h^2*n ∧ (l:ℝ) ≤ h*n ∧ ∃ J : ℕ, J ≤ n ∧ (J:ℝ) ≤ h*n ∧
      ∀ v : ℝ, 0 < v → -44*Real.log (n+1:ℝ)^2 ≤ Real.log v →
        4 * Real.exp (-(1/524288))^n + 2 * ((1+h)^J)⁻¹ ≤ 6 * v * h^l := by
  have hbig : Tendsto (fun n : ℕ => Real.log (n+1:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have ht : Tendsto scale atTop (𝓝 0) := by
    unfold scale
    simpa using Quant.logScale.const_mul 64
  filter_upwards [eventually_ge_atTop 1,hbig.eventually (eventually_ge_atTop ((l:ℝ)+1)),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/524288)] with n hn hL hu
  let L := Real.log (n+1:ℝ)
  let h := scale n
  change (l:ℝ)+1 ≤ L at hL
  have h₁ : 1 ≤ L := by linarith only [hL,Nat.cast_nonneg (α := ℝ) l]
  have h₀ : 0 < L := zero_lt_one.trans_le h₁
  have hh : 0 < h := mul_pos (by norm_num) (div_pos h₀ (by positivity))
  have hs : h ≤ 1 := hu.trans (by norm_num)
  have hd : 2048 * L^2 ≤ h^2*n := Window.scale_lower hn
  have hsq : L ≤ L^2 := by nlinarith only [h₁]
  have hd' : 2 ≤ h^2*n := by linarith only [hd,h₁,hsq]
  have hw : h^2*n ≤ h*n :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hh.le hs (by decide : 2 ≠ 0))
      (Nat.cast_nonneg _)
  have hl : (l:ℝ) ≤ h*n := by linarith only [hL,hsq,hd,hw,h₁]
  let J := ⌊h*n⌋₊
  have hj : (J:ℝ) ≤ h*n := Nat.floor_le (by positivity)
  have hj' : h*n/2 ≤ J := by linarith only [Nat.lt_floor_add_one (h*n),hd',hw]
  have hJ : J ≤ n := (Nat.cast_le (α := ℝ)).mp
    (hj.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs))
  refine ⟨hn,h₁,hh,hu,by linarith only [hd'],hl,J,hJ,hj,fun v hv hc => ?_⟩
  have he : Real.exp (-L) ≤ h := by
    rw [Real.exp_neg,Real.exp_log (by positivity : 0 < (n+1:ℝ)),inv_eq_one_div,
      div_le_iff₀ (by positivity)]
    linarith only [hd',hw,hh]
  have hc' := Window.comparison h₀.le (show (l:ℝ) ≤ L by linarith only [hL]) he hv hc
  have hg := (Window.geometric hh hs hd hj').trans hc'
  have hr := (Window.rare hh hu hd).trans hc'
  linarith only [hg,hr]

end
end MayerRatios.Difference
