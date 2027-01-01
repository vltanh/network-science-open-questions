module

public import ReceiverTest.MomentSums
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma variance_pos (d : ℝ) (hd : 0 < d) : 0 < devianceVariance d := by
  have hm : ∃ k : ℕ, D d k ≠ phi d := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    norm_num [D,Real.log_div (by norm_num : (2:ℝ) ≠ 0) hd.ne', Real.log_div one_ne_zero hd.ne'] at h₀ h₁ h₂
    linarith only [h₀,h₁,h₂,Real.log_pos (by norm_num : (1:ℝ) < 2)]
  obtain ⟨k,hk⟩ := hm
  unfold devianceVariance
  exact (devianceSquareSum d hd).1.summable.tsum_pos
    (fun j => mul_nonneg (prob_nonneg _ hd j) (sq_nonneg _)) k
    (mul_pos (by unfold prob; positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)))

private lemma fourth_bound (y u B : ℝ) (hu : 0 ≤ u) (hub : u ≤ B) :
    (y-u)^4 ≤ 16*((y-B)^4+B^4) := by
  have hb := hu.trans hub
  have h : |y-u| ≤ |y-B|+B := by
    apply (abs_sub_le y B u).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hub)]
    linarith
  have he (x : ℝ) : |x|^4 = x^4 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,pow_mul]
  rw [← he]
  rcases le_total |y-B| B with ha|ha
  · apply (pow_le_pow_left₀ (abs_nonneg _) (show |y-u| ≤ 2*B by linarith) 4).trans
    linarith only [show 0 ≤ (y-B)^4 by positivity]
  · apply (pow_le_pow_left₀ (abs_nonneg _) (show |y-u| ≤ 2*|y-B| by linarith) 4).trans
    rw [mul_pow,he]
    linarith only [show 0 ≤ B^4 by positivity]

private lemma variance_majorant {u a B : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ B)
    (k : ℕ) :
    ‖prob u k * (D u k - phi u)^2‖ ≤ Real.exp B *
      (64 * (prob B k * ((k:ℝ)-B)^4 + prob B k * B^4) / a^2 + prob B k * 4) := by
  have hu := ha.trans_le hau
  have hB := hu.trans_le hub
  have h₁ : prob u k ≤ Real.exp B * prob B k := by
    rw [prob,prob,← mul_div_assoc,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    gcongr
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : (D u k - phi u)^2 ≤ (D u k)^2 + 4 := by
    have h := phi_bounds u hu
    have h' := (quadratic_bounds k u (Nat.cast_nonneg _) hu).1
    nlinarith [mul_nonneg h' h.1]
  have h₃ : (D u k)^2 ≤ 64*(((k:ℝ)-B)^4+B^4)/a^2 := by
    obtain ⟨h,h'⟩ := quadratic_bounds k u (Nat.cast_nonneg _) hu
    apply (pow_le_pow_left₀ h h' 2).trans
    rw [show (2*((k:ℝ)-u)^2/u)^2 = 4*((k:ℝ)-u)^4/u^2 by ring]
    apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
    linarith only [fourth_bound k u B hu.le hub]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (prob_nonneg _ hu _) (sq_nonneg _))]
  apply le_trans (mul_le_mul h₁ (h₂.trans (add_le_add_left h₃ _)) (sq_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (prob_nonneg _ hB _)))
  apply le_of_eq
  ring

lemma variance_continuous : ContinuousOn devianceVariance (Set.Ioi 0) := by
  intro d hd
  change 0 < d at hd
  let B := 2*d
  let a := d/2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < B := by unfold B; positivity
  have mem : Set.Icc a B ∈ 𝓝 d := Icc_mem_nhds (by unfold a; linarith) (by unfold B; linarith)
  have sm := (poissonMean B hb).1
  have majorant := (((((central_moments B hb).2.1.add (sm.mul_right (B^4))).mul_left
    64).div_const (a^2)).add (sm.mul_right 4)).mul_left (Real.exp B)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt
    (continuousOn_tsum (s := Set.Icc a B) (f := fun k x => prob x k * (D x k - phi x)^2) ?_
      majorant.summable (fun k u hu => variance_majorant ha hu.1 hu.2 k)) mem)
  intro k x hx
  have hx₀ := ha.trans_le hx.1
  have hp : ContinuousAt (fun u => prob u k) x := by unfold prob; fun_prop
  have hd : ContinuousAt (fun u => D u k) x := by
    by_cases hk : k = 0
    · simp only [hk,D,Nat.cast_zero,zero_mul,sub_zero,zero_add]
      fun_prop
    have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : ContinuousAt (fun u : ℝ => Real.log (k/u)) x :=
      (Real.continuousAt_log (div_ne_zero hk₀ hx₀.ne')).comp (continuousAt_const.div continuousAt_id hx₀.ne')
    unfold D
    exact continuousAt_const.mul (((continuousAt_const.mul hc).sub continuousAt_const).add continuousAt_id)
  exact (hp.mul ((hd.sub ((phi_deriv x hx₀).continuousAt)).pow 2)).continuousWithinAt

end ReceiverTest
