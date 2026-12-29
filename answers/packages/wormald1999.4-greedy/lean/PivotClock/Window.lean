module

public import PivotClock.Tails

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PivotClock

open Real MeasureTheory

lemma halfLog {x : ℝ} (hx : 0 < x) : log x ≤ x/2 := by
  have h := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_div hx.ne' (by norm_num)] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma budget {R : ℝ} (hr : 6 ≤ R) :
    exp (rad R - R^2/2) * (R^4 * exp (1 - rad R)) +
    2 * exp (-rad R - R^2/2) * (R^4 * exp (1 + rad R)) ≤ 1/R := by
  have pr : 0 < R := by linarith
  have e : 3*R^5 * exp (1-R^2/2) ≤ 1 := by
    rw [← log_le_log_iff (by positivity) (by norm_num), log_one,
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_exp]
    norm_num
    nlinarith [halfLog pr, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (le_div_iff₀ pr).mpr
  convert e using 1
  have l : exp (rad R - R^2/2) * exp (1-rad R) = exp (1-R^2/2) := by
    rw [← exp_add]; congr 1; ring
  have h : exp (-rad R - R^2/2) * exp (1+rad R) = exp (1-R^2/2) := by
    rw [← exp_add]; congr 1; ring
  linear_combination (R^5)*l + 2*(R^5)*h

/-- A unit of the auxiliary clock controls elapsed time and derivative loss. See `lem:window`. -/
theorem windowBound (R j T H B : ℝ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : Window R j T H B) (hh : H ≤ 1) :
    |T - H| ≤ 5/R ∧ B ≤ exp (-j/3) + 1/R := by
  obtain ⟨Ω,m,μ,w,u,v,k,ok,it,ih,il,ir,ib,et,eh,eb,lo,hi⟩ := hw
  let f (x : Ω) := pen R (w x) (u x) (k x)
  have pr : 0 < R := by linarith
  have ip : Integrable f μ :=
    (il.const_mul (exp (rad R - R^2/2))).add (ir.const_mul (2*exp (-rad R - R^2/2)))
  have ep : (∫ x, f x ∂μ) ≤ 1/R := by
    unfold f pen
    rw [integral_add (il.const_mul _) (ir.const_mul _),integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left lo (by positivity))
      (mul_le_mul_of_nonneg_left hi (by positivity))).trans (budget hr)
  have point (x : Ω) := localCost R j (w x) (u x) (v x) (k x) hr hj
    (ok x).1 (ok x).2.2.1 (ok x).2.2.2.1 (ok x).2.2.2.2
  have ta : |T-H| ≤ 2/R*T + 1/R := by
    have h : (∫ x, |1-k x / w x| ∂μ) ≤ ∫ x, (2/R)*1 + f x ∂μ := by
      apply integral_mono (it.sub ih).abs ((it.const_mul _).add ip)
      intro x
      change |1 - k x / w x| ≤ (2/R) * 1 + f x
      rw [mul_one]
      exact (point x).1
    rw [integral_add (it.const_mul _) ip,integral_const_mul,et] at h
    rw [← et, ← eh, ← integral_sub it ih]
    apply le_trans abs_integral_le_integral_abs
    rw [et]
    exact h.trans (add_le_add le_rfl ep)
  constructor
  · have m1 : |T-H| * R ≤ 2*T + 1 := by
      field_simp at ta
      linarith
    have m2 : T ≤ 2 := by
      nlinarith [le_abs_self (T-H),abs_nonneg (T-H)]
    exact (le_div_iff₀ pr).mpr (by linarith)
  · have h : (∫ x, debit (w x) (v x) (k x) ∂μ) ≤
        ∫ x, exp (-j/3) * (k x / w x) + f x ∂μ := by
      exact integral_mono ib ((ih.const_mul _).add ip) (fun x => (point x).2)
    rw [eb,integral_add (ih.const_mul _) ip,integral_const_mul,eh] at h
    exact h.trans (add_le_add (mul_le_of_le_one_right (exp_pos _).le hh) ep)

end PivotClock
