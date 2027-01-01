module

public import ReceiverTest.Unique

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma coeff_shift (d : ℝ) (k : ℕ) :
    d^2 * (d^2 * prob d k * trapError k) - (d/6) * prob d (k+3) =
      prob d (k+4) * errorCoeff k := by
  have h₂ : d^2 * prob d (k+2) =
      prob d (k+4)*((k:ℝ)+3)*(k+4) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (2:ℝ)+1=3 by norm_num,
      show (2:ℝ)+2=4 by norm_num] using shifted_prob d (k+2)
  have h₃ : d * prob d (k+3) = prob d (k+4)*((k:ℝ)+4) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (3:ℝ)+1=4 by norm_num]
      using (prob_step d (k+3)).symm
  rw [shifted_prob d k,← mul_assoc,← mul_assoc,← mul_assoc,h₂,
    div_mul_eq_mul_div,h₃,errorCoeff]
  ring

private lemma coeff_sum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k => prob d (k+4)*errorCoeff k)
      (prob d 1/6 + 4*prob d 2/3 - 5*prob d 3/2 -
        d^4*(deriv meanGap d + 1/(6*d^3))) := by
  have h := ((trap_series d hd).mul_left (d^2)).sub ((prob_tail d hd 3).mul_left (d/6))
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  have h₀ : prob d 1 = d*prob d 0 := by simpa using prob_step d 0
  have h₁ : prob d 2 * 2 = d*prob d 1 := by simpa [one_add_one_eq_two] using prob_step d 1
  have h₂ : prob d 3 * 3 = d*prob d 2 := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using prob_step d 2
  have ht : d^4*(1/(6*d^3)) = d/6 := by field_simp
  rw [show prob d 1/6 + 4*prob d 2/3 - 5*prob d 3/2 -
      d^4*(deriv meanGap d + 1/(6*d^3)) =
    d^2*((prob d 0 - prob d 1)/2 - d^2*deriv meanGap d) -
      d/6*(1-(prob d 0+prob d 1+prob d 2)) by
    rw [mul_add (d^4),ht]
    linarith only [h₀,h₁,h₂,congrArg (d*·) h₀,congrArg (d*·) h₁]]
  exact h.congr_fun fun k => (coeff_shift d k).symm

lemma gap_error_deriv (d : ℝ) (hd : 0 < d) :
    |deriv meanGap d + 1/(6*d^3)| ≤ 3/d^4 := by
  have h := coeff_sum d hd
  have h₀ := h.nonneg fun k => mul_nonneg (prob_nonneg d hd _) (coeff_bounds k).1
  have h₁ := hasSum_le (fun k => mul_le_mul_of_nonneg_left (coeff_bounds k).2 (prob_nonneg d hd _))
    h ((prob_tail d hd 4).mul_right (4/3))
  have h₂ := (prob_tail d hd 4).nonneg fun k => prob_nonneg d hd _
  simp only [sum_range_succ,sum_range_zero,zero_add] at h₁ h₂
  rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_pos (by positivity : (0:ℝ) < d^4),
    ← abs_mul,abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,prob_nonneg d hd 0,prob_nonneg d hd 1,
    prob_nonneg d hd 2,prob_nonneg d hd 3]

/-- The normalized discrepancy tends to zero. See `lem:bias`. -/
theorem poissonVanish :
    (∀ d : ℝ, 0 < d → |(phi d - 1)/(2*d)| ≤ 1/(2*d)) ∧
    Filter.Tendsto (fun d => (phi d - 1)/(2*d)) Filter.atTop (nhds 0) := by
  refine ⟨fun d hd => abs_le.mpr ⟨gap_lower d hd,gap_upper d hd⟩,?_⟩
  have hl : Tendsto (fun d : ℝ => -(1/(2*d))) atTop (𝓝 0) := by
    simpa only [neg_zero] using reciprocal_limit.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl reciprocal_limit
    ((eventually_gt_atTop (0:ℝ)).mono gap_lower) ((eventually_gt_atTop (0:ℝ)).mono gap_upper)

private lemma bound_from_derivative (f : ℝ → ℝ) (hlim : Tendsto f atTop (𝓝 0))
    (hf : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x)
    (bound : ∀ x : ℝ, 0 < x → |deriv f x| ≤ 3/x^4) (d : ℝ) (hd : 0 < d) :
    |f d| ≤ 1/d^3 := by
  let q := fun x : ℝ => 1/x^3
  have hq (x : ℝ) (hx : 0 < x) : HasDerivAt q (-(3/x^4)) x := by
    convert (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_pow 3 x) (by positivity) using 1
    norm_num
    field_simp
  have hp : Tendsto q atTop (𝓝 0) := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_div_atTop 1
  have hlo (x : ℝ) (hx : 0 < x) := (hf x hx).hasDerivAt.fun_sub (hq x hx)
  have hhi (x : ℝ) (hx : 0 < x) := (hf x hx).hasDerivAt.fun_add (hq x hx)
  have h₁ : MonotoneOn (fun x => f x - q x) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) ?_
      (f' := fun x => deriv f x - -(3/x^4)) ?_ ?_
    · exact fun x hx => (hlo x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hlo x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => sub_nonneg.mpr (abs_le.mp (bound x (interior_subset hx))).1
  have h₂ : AntitoneOn (fun x => f x + q x) (Set.Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) ?_
      (f' := fun x => deriv f x + -(3/x^4)) ?_ ?_
    · exact fun x hx => (hhi x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hhi x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      linarith only [(abs_le.mp (bound x (interior_subset hx))).2]
  have ha : f d - q d ≤ 0 - 0 := by
    apply ge_of_tendsto (hlim.sub hp)
    filter_upwards [eventually_ge_atTop d] with x hx
    exact h₁ hd (hd.trans_le hx) hx
  have hb : 0 + 0 ≤ f d + q d := by
    apply le_of_tendsto (hlim.add hp)
    filter_upwards [eventually_ge_atTop d] with x hx
    exact h₂ hd (hd.trans_le hx) hx
  change |f d| ≤ q d
  rw [abs_le]
  constructor <;> linarith only [ha,hb]

lemma gap_error (d : ℝ) (hd : 0 < d) :
    |meanGap d - 1/(12*d^2)| ≤ 1/d^3 := by
  let f := fun t => meanGap t - 1/(12*t^2)
  have ht (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (deriv meanGap x + 1/(6*x^3)) x := by
    have ha : HasDerivAt (fun y : ℝ => 1/(12*y^2)) (-(1/(6*x^3))) x := by
      convert (hasDerivAt_const x (1:ℝ)).fun_div
        ((hasDerivAt_pow 2 x).const_mul 12) (by positivity) using 1
      norm_num
      field_simp
      ring
    simpa only [sub_neg_eq_add] using (diff_gap x hx).hasDerivAt.fun_sub ha
  refine bound_from_derivative f ?_ (fun x hx => (ht x hx).differentiableAt) ?_ d hd
  · have h₁ : Tendsto meanGap atTop (𝓝 0) := poissonVanish.2
    have h₂ : Tendsto (fun x : ℝ => 1/(12*x^2)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ)<12)).const_div_atTop 1
    simpa only [sub_zero] using h₁.sub h₂
  · intro x hx
    rw [(ht x hx).deriv]
    exact gap_error_deriv x hx


/-- Explicit bounds on the bias and its derivative. See `lem:bias`. -/
theorem poissonExpansion (d : ℝ) (hd : 0 < d) :
    |phi d - 1 - 1/(6*d)| ≤ 2/d^2 ∧
    |deriv phi d + 1/(6*d^2)| ≤ 8/d^3 := by
  have h := gap_error d hd
  have h' := gap_error_deriv d hd
  constructor
  · rw [show phi d - 1 - 1/(6*d) = 2*d*(meanGap d - 1/(12*d^2)) by
      rw [meanGap]; field_simp; ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*d)]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2*d))
    exact le_of_eq (by field_simp)
  · rw [(phi_deriv d hd).deriv,show 2*meanGap d + 2*d*deriv meanGap d + 1/(6*d^2) =
      2*(meanGap d-1/(12*d^2)) + 2*d*(deriv meanGap d + 1/(6*d^3)) by field_simp; ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<2*d)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ)≤2*d)))
    exact le_of_eq (by field_simp; ring)

end ReceiverTest
