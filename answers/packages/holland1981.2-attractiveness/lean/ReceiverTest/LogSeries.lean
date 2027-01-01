module

public import ReceiverTest.LogError
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma prob_nonneg (d : ℝ) (hd : 0 < d) (k : ℕ) : 0 ≤ prob d k := by
  unfold prob
  positivity

lemma prob_step (d : ℝ) (k : ℕ) : prob d (k+1)*((k:ℝ)+1) = d*prob d k := by
  rw [prob,prob,Nat.factorial_succ,pow_succ]
  push_cast
  have hp : (0:ℝ) < k.factorial := by positivity
  field_simp

lemma prob_first (d : ℝ) (hd : 0 < d) : HasSum (fun k : ℕ => prob d k * k) d := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one,prob_step]
  simpa only [mul_one] using ((poissonMean d hd).1.mul_left d)

private def raw (k : ℕ) (x : ℝ) := x^k/(k.factorial:ℝ)
private def term (k : ℕ) (x : ℝ) := raw (k+1) x * Real.log ((k:ℝ)+2)
private def step (k : ℕ) (x : ℝ) := raw k x * Real.log ((k:ℝ)+2)
def logMean (d : ℝ) := ∑' k : ℕ, prob d k * Real.log (k+1)

private lemma scale_prob (x : ℝ) (k : ℕ) : Real.exp x * prob x k = raw k x := by
  rw [prob,raw,← mul_div_assoc,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

private lemma term_sum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k => term k d) (Real.exp d*logMean d) := by
  have hs := (hasSum_nat_add_iff' 1).mpr ((poissonMean d hd).2.2.1.hasSum)
  simp only [sum_range_one,Nat.cast_zero,zero_add,Real.log_one,mul_zero,sub_zero] at hs
  refine (hs.mul_left (Real.exp d)).congr_fun fun k => ?_
  rw [term,← scale_prob,← mul_assoc]
  push_cast
  rw [add_assoc,one_add_one_eq_two]

private lemma step_summable (d : ℝ) (hd : 0 < d) :
    Summable (fun k => step k d) := by
  have h := (((prob_first d hd).add (poissonMean d hd).1).mul_left (Real.exp d)).summable
  refine Summable.of_nonneg_of_le ?_ ?_ h
  · intro k
    exact mul_nonneg (by unfold raw; positivity) (Real.log_nonneg (by
      linarith only [Nat.cast_nonneg (α := ℝ) k]))
  · intro k
    have h₁ : Real.log ((k:ℝ)+2) ≤ (k:ℝ)+1 := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+2)]
    rw [step,← scale_prob]
    have hp := prob_nonneg d hd k
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    exact le_of_eq (by ring)

private lemma term_deriv (k : ℕ) (x : ℝ) : HasDerivAt (term k) (step k x) x := by
  convert (((hasDerivAt_pow (k+1) x).div_const ((k+1).factorial:ℝ)).mul_const
    (Real.log ((k:ℝ)+2))) using 1
  · funext x; simp only [term,raw]
  rw [step,raw,Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  have hp : (0:ℝ) < k.factorial := by positivity
  field_simp

private lemma term_series_deriv (d : ℝ) (hd : 0 < d) :
    HasDerivAt (fun x => ∑' k, term k x) (∑' k, step k d) d := by
  have hmem : d ∈ Set.Ioo 0 (d+1) := ⟨hd, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := term) (g' := step)
    (step_summable (d+1) (by positivity)) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => term_deriv k y) ?_ hmem (term_sum d hd).summable hmem
  intro k y hy
  have hy₀ := (Set.mem_Ioo.mp hy).1
  have hlog := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k] :
    (1:ℝ) ≤ k+2)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ step k y by unfold step raw; positivity)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hy₀.le (Set.mem_Ioo.mp hy).2.le _) (by positivity)) hlog

lemma logMean_deriv (d : ℝ) (hd : 0 < d) :
    DifferentiableAt ℝ logMean d ∧
      HasSum (fun k => prob d k * logStep k) (deriv logMean d) := by
  have he : logMean =ᶠ[𝓝 d] fun x => Real.exp (-x) * ∑' k, term k x := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    rw [(term_sum x hx).tsum_eq,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have h := (((hasDerivAt_id' d).neg.exp).fun_mul (term_series_deriv d hd)).congr_of_eventuallyEq he
  refine ⟨h.differentiableAt,?_⟩
  have h₁ := ((step_summable d hd).hasSum.mul_left (Real.exp (-d))).sub
    (poissonMean d hd).2.2.1.hasSum
  rw [h.deriv,(term_sum d hd).tsum_eq]
  simp only [Pi.neg_apply]
  rw [show Real.exp (-d)* -1*(Real.exp d*logMean d) +
      Real.exp (-d)*(∑' k, step k d) = Real.exp (-d)*(∑' k, step k d) - logMean d by
    rw [Real.exp_neg]; field_simp; ring]
  refine h₁.congr_fun fun k => ?_
  rw [logStep,step,raw,prob]
  ring

def meanGap (d : ℝ) := (phi d-1)/(2*d)

lemma gap_eq (d : ℝ) (hd : 0 < d) :
    meanGap d = logMean d - Real.log d - 1/(2*d) := by
  rw [meanGap,(poissonMean d hd).2.2.2,logMean]
  field_simp

lemma gap_deriv (d : ℝ) (hd : 0 < d) :
    HasDerivAt meanGap (deriv logMean d - 1/d + 1/(2*d^2)) d := by
  have he : meanGap =ᶠ[𝓝 d] fun x => logMean x - Real.log x - 1/(2*x) := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact gap_eq x hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have ht := ((logMean_deriv d hd).1.hasDerivAt).fun_sub ((hasDerivAt_id' d).log hd.ne')
  convert ht.fun_sub ((hasDerivAt_const d (1:ℝ)).fun_div
    ((hasDerivAt_id' d).const_mul 2) (by positivity)) using 1
  field_simp
  ring

lemma diff_gap (d : ℝ) (hd : 0 < d) : DifferentiableAt ℝ meanGap d :=
  (gap_deriv d hd).differentiableAt

lemma phi_deriv (d : ℝ) (hd : 0 < d) :
    HasDerivAt phi (2*meanGap d + 2*d*deriv meanGap d) d := by
  have he : phi =ᶠ[𝓝 d] fun x => 1 + 2*x*meanGap x := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    rw [meanGap,mul_div_cancel₀ _ (mul_pos (by norm_num) (show 0 < x from hx)).ne']
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [mul_one] using
    ((((hasDerivAt_id' d).const_mul 2).fun_mul (diff_gap d hd).hasDerivAt).const_add 1)

lemma gap_lower (d : ℝ) (hd : 0 < d) : -(1/(2*d)) ≤ meanGap d := by
  have hphi : 0 ≤ phi d := by
    apply tsum_nonneg
    intro k
    refine mul_nonneg (prob_nonneg d hd k) ?_
    by_cases hk : k = 0
    · simp [D,hk,hd.le]
    have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have h := Real.log_le_sub_one_of_pos (div_pos hd hp)
    rw [Real.log_div hd.ne' hp.ne'] at h
    have h₁ := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub (k:ℝ) _ 1,mul_div_cancel₀ _ hp.ne'] at h₁
    rw [D,Real.log_div hp.ne' hd.ne']
    linarith only [h₁]
  rw [meanGap,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [hphi]) (by positivity)

lemma gap_upper (d : ℝ) (hd : 0 < d) : meanGap d ≤ 1/(2*d) := by
  have h : logMean d - Real.log d ≤ 1/d := by
    obtain ⟨hl,_,hs,_⟩ := poissonMean d hd
    have hsum := hs.hasSum.sub (hl.mul_right (Real.log d))
    have ht := (((prob_first d hd).add hl).mul_right (1/d)).sub hl
    rw [show (d+1)*(1/d)-1 = 1/d by field_simp; ring] at ht
    rw [one_mul] at hsum
    refine hasSum_le ?_ hsum ht
    intro k
    have hp : 0 < (k:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hd)
    rw [Real.log_div hp.ne' hd.ne'] at h
    apply le_trans (le_of_eq (mul_sub (prob d k) (Real.log ((k:ℝ)+1)) (Real.log d)).symm)
    apply le_trans (mul_le_mul_of_nonneg_left h (prob_nonneg d hd k))
    exact le_of_eq (by ring)
  rw [gap_eq d hd,show (1:ℝ)/(2*d) = (1/d)/2 by ring]
  linarith only [h]

end ReceiverTest
