module

public import RankTilt.FarMoments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

variable {θ z c : ℝ}

/-- The optimizing generating parameter has mean equal to the prescribed residual degree. -/
theorem stationaryProfile {θ : ℝ} (hθ : 0 < θ) :
    ∃ z : ℝ, 0 < z ∧ degreeMean z = θ ∧ profile θ = rate θ z := by
  obtain ⟨z,hz,he⟩ := meanSurjective hθ
  refine ⟨z,hz,he,IsLeast.csInf_eq ⟨⟨z,hz,rfl⟩,?_⟩⟩
  rintro x ⟨w,hw,rfl⟩
  rw [←he]
  exact rateMinimum hz hw

theorem profile_le (hθ : 0 < θ) (hz : 0 < z) : profile θ ≤ rate θ z := by
  obtain ⟨w,hw,he,hp⟩ := stationaryProfile hθ
  rw [hp,←he]
  exact rateMinimum hw hz

theorem quadratic_rate (hθ : 0 < θ) :
    rate θ (θ^2) ≤ 1 + 2*Real.log 2 - Real.log θ := by
  have hu := (seriesBounds (θ^2) (sq_nonneg _)).2.trans (min_le_right _ _)
  rw [Real.sqrt_sq hθ.le] at hu
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/θ by positivity)
  rw [show 2/θ*(2*θ)=4 by field_simp; ring] at hh
  rw [rate,Real.log_pow,Nat.cast_ofNat]
  linarith

theorem root_end (hθ : 0 < θ) (hs : θ ≤ 1) :
    Real.log θ - 3 ≤ profile θ := by
  obtain ⟨w,hw,he,hp⟩ := stationaryProfile hθ
  have hv := (degreeMeanBounds _ hw).2.2
  rw [he] at hv
  have hu : w ≤ 2*θ := by nlinarith
  have hh := Real.log_le_log hw hu
  rw [Real.log_mul (by norm_num) hθ.ne'] at hh
  have hx := Real.log_nonneg (series_one_le hw.le)
  rw [hp,rate]
  linarith [mul_nonneg (show 0 ≤ 2/θ by positivity) hx]

theorem objective_cap (hc : 0 < c) (hθ : 0 < θ) :
    objective c θ ≤ 2*c^2 := by
  have hi := (profile_le hθ (sq_pos_of_pos hθ)).trans (quadratic_rate hθ)
  have hh := Real.log_le_sub_one_of_pos (show 0 < 4*c^2/θ by positivity)
  rw [Real.log_div (by positivity) hθ.ne',Real.log_mul (by norm_num)
    (by positivity),show (4:ℝ)=2^2 by norm_num,Real.log_pow,Real.log_pow,Nat.cast_ofNat] at hh
  rw [le_sub_iff_add_le,le_div_iff₀ hθ] at hh
  unfold objective
  linarith only [hh,mul_le_mul_of_nonneg_left hi hθ.le]

theorem rate_bounded (hc : 0 < c) : BddAbove (objective c '' Set.Ioi 0) := by
  refine ⟨2*c^2,?_⟩
  rintro x ⟨θ,hθ,rfl⟩
  exact objective_cap hc hθ

theorem rate_sup (hc : 0 < c) (hθ : 0 < θ) :
    objective c θ ≤ extremeRate c := le_csSup (rate_bounded hc) ⟨θ,hθ,rfl⟩

theorem rate_sup_le {C : ℝ} (h : ∀ θ : ℝ, 0 < θ → objective c θ ≤ C) :
    extremeRate c ≤ C := by
  refine csSup_le ⟨objective c 1,1,zero_lt_one,rfl⟩ ?_
  rintro x ⟨θ,hθ,rfl⟩
  exact h θ hθ

theorem rate_nonnegative (hc : 0 < c) : 0 ≤ extremeRate c := by
  have h₀ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_zero,one_mul] at h₀
  simp only [pow_one] at h₁
  have ht := ((h₀.const_mul (2*Real.log c-3)).sub h₁).div_const 2
  rw [mul_zero,sub_zero,zero_div] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hp := Real.exp_pos (-x)
  have hu := root_end hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  rw [Real.log_exp] at hu
  refine le_trans ?_ (rate_sup hc hp)
  unfold objective
  linarith only [mul_le_mul_of_nonneg_right hu hp.le]

theorem objective_stationary (c : ℝ) (hz : 0 < z) :
    objective c (degreeMean z) =
      degreeMean z / 2 * (2*Real.log c + rate (degreeMean z) z) := by
  have hθ := (degreeMeanBounds _ hz).1
  have hq : profile (degreeMean z) = rate (degreeMean z) z := by
    obtain ⟨w,hw,_,he⟩ := stationaryProfile hθ
    exact le_antisymm (profile_le hθ hz) (he.symm ▸ rateMinimum hz hw)
  rw [objective,hq]

/-- The rate vanishes exactly up to the critical multiplier. -/
theorem extremeSign (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 ≤ extremeRate c ∧ extremeRate c ≤ 2*c^2 ∧
      (extremeRate c = 0 ↔ c ≤ multiplier u) ∧
      (0 < extremeRate c ↔ multiplier u < c) := by
  obtain ⟨hp,hi,hj⟩ := variational _ hu h
  have hs (hb : c ≤ multiplier u) : extremeRate c = 0 := by
    refine le_antisymm (rate_sup_le ?_) (rate_nonnegative hc)
    intro θ hθ
    obtain ⟨z,hz,hz'⟩ := hi θ hθ
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith [Real.log_le_log hc hb,profile_le hθ hz]
  have ht (hb : multiplier u < c) : 0 < extremeRate c := by
    have hθ := (degreeMeanBounds _ hu).1
    refine lt_of_lt_of_le ?_ (rate_sup hc hθ)
    rw [objective_stationary c hu]
    exact mul_pos (by positivity) (by linarith [hj u hu,Real.log_lt_log hp hb])
  refine ⟨rate_nonnegative hc,rate_sup_le (fun _ => objective_cap hc),⟨?_,hs⟩,⟨?_,ht⟩⟩
  · intro he
    exact le_of_not_gt (fun hgt => (ht hgt).ne' he)
  · intro he
    exact lt_of_not_ge (fun hle => he.ne' (hs hle))

theorem cutoff_rate (hθ : 0 < θ) (ht : degreeCut c < θ) :
    2*Real.log c + profile θ + 1 ≤ 0 := by
  have hh := Real.log_lt_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hh
  linarith [(profile_le hθ (sq_pos_of_pos hθ)).trans (quadratic_rate hθ)]

theorem perturbed_objective {a : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    θ/2*(2*Real.log c+profile θ+a) ≤ extremeRate c + degreeCut c*a := by
  rcases le_or_gt θ (degreeCut c) with ht|ht
  · have hh := rate_sup hc hθ
    unfold objective at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (show θ/2 ≤ degreeCut c by linarith) ha.1]
  have hh := cutoff_rate hθ ht
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [ha.2])).trans
    (add_nonneg (rate_nonnegative hc) (mul_nonneg (Real.exp_pos _).le ha.1))

/-- Uniform control of the optimized terminal exponent, including unbounded residual degrees. -/
theorem rootExponent {n d q : ℕ} {s c : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hs : 0 < s) (hc : 0 < c) (hx : sizeError n d s c ≤ 1) :
    let θ := 2*(q:ℝ)/d
    ∃ z : ℝ, 0 < z ∧ z ≤ θ*(θ+1) ∧
      q*(Real.log ((d:ℝ)^2/n)+rate θ z+100/s) ≤
      d*(extremeRate c + degreeCut c*sizeError n d s c) := by
  let θ := 2*(q:ℝ)/d
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨z,hz,he,hp⟩ := stationaryProfile hθ
  have hz' := (degreeMeanBounds _ hz).2.2
  rw [he] at hz'
  refine ⟨z,hz,hz',?_⟩
  have hh := perturbed_objective hc hθ
    (show sizeError n d s c ∈ Set.Icc (0:ℝ) 1 from ⟨by unfold sizeError; positivity,hx⟩)
  have h₁ : Real.log ((d:ℝ)^2/n)+rate θ z+100/s ≤
      2*Real.log c + profile θ + sizeError n d s c := by
    rw [hp,sizeError]
    linarith [le_abs_self (Real.log ((d:ℝ)^2/n)-2*Real.log c)]
  have h₂ : (q:ℝ) = d*(θ/2) := by unfold θ; field_simp
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans ?_
  rw [h₂,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

/-- An upper bound with leading constant two by a quadratic generating parameter. -/
theorem growingExponent {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) (hq : 0 < q) (s : ℝ) :
    let θ := 2*(q:ℝ)/d
    q*(Real.log ((d:ℝ)^2/n)+rate θ (θ^2)+100/s) ≤
      2*Real.exp (100/s)*largeRate n d := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  let θ := 2*(q:ℝ)/d
  have hθ : 0 < θ := by unfold θ; positivity
  let Z := 2*Real.exp (100/s)*largeRate n d
  have hh : Real.log ((d:ℝ)^2/n)+1+2*Real.log 2-Real.log θ+100/s = 1+Real.log (Z/q) := by
    unfold θ Z largeRate
    rw [Real.log_div (by positivity) hn'.ne',Real.log_div (by positivity) hd'.ne',
      Real.log_div (by positivity) hq'.ne',Real.log_mul (by norm_num) hq'.ne',
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
        (Real.exp_pos _).ne',Real.log_div (by positivity) hn'.ne',Real.log_exp,
      Real.log_pow,Real.log_pow]
    norm_num
    ring
  have hZ : 0 < Z := by unfold Z largeRate; positivity
  have hv := Real.log_le_sub_one_of_pos (div_pos hZ hq')
  have hu := quadratic_rate hθ
  have he : Real.log ((d:ℝ)^2/n)+rate θ (θ^2)+100/s ≤ Z/q := by linarith
  exact (le_div_iff₀' hq').mp he

end RankTilt
