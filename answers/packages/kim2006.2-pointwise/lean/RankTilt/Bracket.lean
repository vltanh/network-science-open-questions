module

public import RankTilt.ExtremeRate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- The extremal value is attained at the degree mean of the unique positive root. -/
theorem criticalOptimization :
    ∃ u : ℝ, (0 < u ∧ 3*degreeMean u = 2*Real.log (series 0 u)) ∧
      (∀ z : ℝ, 0 < z ∧ 3*degreeMean z = 2*Real.log (series 0 z) → z = u) ∧
      sSup (profile '' Set.Ioi 0) = -2*Real.log (multiplier u) ∧
      profile (degreeMean u) = -2*Real.log (multiplier u) ∧
      rate (degreeMean u) u = -2*Real.log (multiplier u) := by
  obtain ⟨u,⟨hu,hc⟩,huniq⟩ := criticalPoint
  have hr : rate (degreeMean u) u = -2*Real.log (multiplier u) := diagonalRoot hu hc
  have hp : profile (degreeMean u) = -2*Real.log (multiplier u) := by
    rw [← hr]
    exact IsLeast.csInf_eq ⟨⟨u,hu,rfl⟩,by
      rintro _ ⟨z,hz,rfl⟩
      exact rateMinimum hu hz⟩
  refine ⟨u,⟨hu,hc⟩,huniq,IsGreatest.csSup_eq ⟨⟨_,degreeMean_pos hu,hp⟩,?_⟩,hp,hr⟩
  rintro _ ⟨θ,hθ,rfl⟩
  obtain ⟨z,hz,he,hp'⟩ := stationaryProfile hθ
  rw [hp',←he,←hr]
  exact diagonalMaximum hu hc hz

namespace Numerical

private theorem half {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 8)
    (k n : ℕ) (hn : 4 ≤ n) :
    2*coefficient k z (n+1) ≤ coefficient k z n := by
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hh : 2*z ≤ (n+1:ℝ)*(n+k+1) := by nlinarith
  have h := mul_le_mul_of_nonneg_right hh (pow_nonneg hz n)
  simp only [coefficient,show n+1+k=n+k+1 by omega,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  nlinarith only [h]

theorem enclose (k N : ℕ) {z a b : ℝ} (hz : 0 ≤ z) (hs : z ≤ 8)
    (hn : 4 ≤ N) (ha : a ≤ ∑ i ∈ range N, coefficient k z i)
    (hb : (∑ i ∈ range N, coefficient k z i) + 2*coefficient k z N ≤ b) :
    a ≤ series k z ∧ series k z ≤ b := by
  let f (i : ℕ) := coefficient k z (i+N)
  have hf : Summable f := (summable_nat_add_iff N).mpr (coeffSum k z).summable
  have h₁ : (∑' i, f i) ≤ 2*coefficient k z N := by
    have h := (((summable_nat_add_iff 1).mpr hf).mul_left 2).tsum_le_tsum
      (fun i => by unfold f; rw [show i+1+N=i+N+1 by omega]; exact half hz hs _ _ (by omega)) hf
    rw [tsum_mul_left] at h
    have h₀ := hf.tsum_eq_zero_add
    rw [show f 0 = coefficient k z N by simp [f]] at h₀
    linarith only [h,h₀]
  have hu := (coeffSum k z).summable.sum_add_tsum_nat_add N
  rw [(coeffSum k z).tsum_eq] at hu
  have h₀ : 0 ≤ ∑' i, f i := tsum_nonneg (fun i => coeff_nonneg k hz (i+N))
  change _ + (∑' i, f i) = _ at hu
  exact ⟨by linarith only [hu,ha,h₀],by linarith only [hu,hb,h₁]⟩


theorem lo₀ : 36.41809398926 ≤ series 0 7.085552745 ∧ series 0 7.085552745 ≤ 36.41809398927 := by
  apply enclose 0 16 (by norm_num) (by norm_num) (by decide)
  all_goals norm_num [sum_range_succ,coefficient,Nat.factorial]

theorem lo₁ : 12.31853478811 ≤ series 1 7.085552745 ∧ series 1 7.085552745 ≤ 12.31853478812 := by
  apply enclose 1 16 (by norm_num) (by norm_num) (by decide)
  all_goals norm_num [sum_range_succ,coefficient,Nat.factorial]

theorem hi₀ : 36.41809401390 ≤ series 0 7.085552747 ∧ series 0 7.085552747 ≤ 36.41809401391 := by
  apply enclose 0 16 (by norm_num) (by norm_num) (by decide)
  all_goals norm_num [sum_range_succ,coefficient,Nat.factorial]

theorem hi₁ : 12.31853479491 ≤ series 1 7.085552747 ∧ series 1 7.085552747 ≤ 12.31853479492 := by
  apply enclose 1 16 (by norm_num) (by norm_num) (by decide)
  all_goals norm_num [sum_range_succ,coefficient,Nat.factorial]

theorem exp_lo : 1.56734517599 ≤ Real.exp 0.44938321735 := by
  have h := (abs_le.mp (Real.exp_bound (x:=0.44938321735) (by norm_num) (n:=12)
    (by decide))).1
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem exp_hi : Real.exp 0.449383217422 ≤ 1.567345176106 := by
  have h := Real.exp_bound' (x:=0.449383217422) (by norm_num) (by norm_num) (n:=12) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem mean_lo : 2.396710492536 ≤ degreeMean 7.085552745 := by
  unfold degreeMean
  rw [le_div_iff₀ (series_pos _ (by norm_num))]
  linarith only [lo₀.2,lo₁.1]

theorem mean_hi : degreeMean 7.085552747 ≤ 2.3967104929173 := by
  unfold degreeMean
  rw [div_le_iff₀ (series_pos _ (by norm_num))]
  linarith only [hi₀.1,hi₁.2]

theorem score_lo : 0 < score 7.085552745 := by
  have hh : series 0 7.085552745 < (1.56734517599:ℝ)^8 :=
    lo₀.2.trans_lt (by norm_num)
  have hb := hh.trans_le (pow_le_pow_left₀ (by norm_num) exp_lo 8)
  rw [← Real.exp_natCast_mul] at hb
  have h := (Real.log_lt_iff_lt_exp (series_pos _ (by norm_num))).mpr hb
  norm_num at h
  unfold score
  linarith only [h,mean_lo]

theorem score_hi : score 7.085552747 < 0 := by
  have hh : (1.567345176106:ℝ)^8 < series 0 7.085552747 :=
    lt_of_lt_of_le (by norm_num) hi₀.1
  have hb := (pow_le_pow_left₀ (Real.exp_pos _).le exp_hi 8).trans_lt hh
  rw [← Real.exp_natCast_mul] at hb
  have h := (Real.lt_log_iff_exp_lt (series_pos _ (by norm_num))).mpr hb
  norm_num at h
  unfold score
  linarith only [h,mean_hi]

end Numerical

open Numerical in
/-- The signs of the score and monotonicity of the mean certify the decimal threshold. -/
theorem criticalBracket {u : ℝ} (hu : 0 < u)
    (hc : 3*degreeMean u = 2*Real.log (series 0 u)) :
    7.085552745 < u ∧ u < 7.085552747 ∧
      0.95481750 < multiplier u ∧ multiplier u < 0.95481752 := by
  obtain ⟨hl,hh⟩ := score_sign_of_root hu hc
  have he : score u = 0 := sub_eq_zero.mpr hc
  have ha : 7.085552745 < u := by
    rcases lt_trichotomy 7.085552745 u with h | h | h
    · exact h
    · exact (score_lo.ne (h.symm ▸ he.symm)).elim
    exact (score_lo.not_gt (hh _ h)).elim
  have hb : u < 7.085552747 := by
    rcases lt_trichotomy u 7.085552747 with h | h | h
    · exact h
    · exact (score_hi.ne (h ▸ he)).elim
    exact (score_hi.not_gt (hl _ (by norm_num) h)).elim
  have hm := degreeMean_pos hu
  have hm₁ := mean_lo.trans_lt (meanIncreasing (by norm_num) hu.le ha)
  have hm₂ := (meanIncreasing hu.le (by norm_num) hb).trans_le mean_hi
  have hv : 0 < multiplier u := by unfold multiplier; positivity
  have hsq : multiplier u ^ 2 = u^2/(4 * degreeMean u^3) := by
    rw [multiplier,div_pow,mul_pow,Real.sq_sqrt hm.le]
    ring
  refine ⟨ha,hb,?_,?_⟩
  · rw [←sq_lt_sq₀ (by norm_num) hv.le,hsq,lt_div_iff₀ (by positivity)]
    have h₁ := pow_lt_pow_left₀ hm₂ hm.le (show 3 ≠ 0 by decide)
    have h₂ := pow_lt_pow_left₀ ha (by norm_num) (show 2 ≠ 0 by decide)
    linarith only [h₁,h₂]
  rw [←sq_lt_sq₀ hv.le (by norm_num),hsq,div_lt_iff₀ (by positivity)]
  have h₁ := pow_lt_pow_left₀ hm₁ (by norm_num) (show 3 ≠ 0 by decide)
  have h₂ := pow_lt_pow_left₀ hb hu.le (show 2 ≠ 0 by decide)
  linarith only [h₁,h₂]

end RankTilt
