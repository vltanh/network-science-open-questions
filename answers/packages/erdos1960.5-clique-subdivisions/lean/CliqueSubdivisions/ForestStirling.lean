module

public import CliqueSubdivisions.ForestRenewal
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The pairing count times the tilted degree coefficient bounds the
weight of the simple internal graphs. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Stirling Real Simplicity

private lemma power_form (n : ℕ) :
    ((n:ℝ)/exp 1)^n = (n:ℝ)^n * exp (-n) := by
  rw [div_pow,← exp_natCast_mul,mul_one,exp_neg,div_eq_mul_inv]

lemma factorial_upper {n : ℕ} (hn : 0 < n) :
    (n.factorial:ℝ) ≤ 3*√n*(n:ℝ)^n * exp (-n) := by
  have h : stirlingSeq n ≤ stirlingSeq 1 := by
    cases n with
    | zero => omega
    | succ n => exact stirlingSeq'_antitone (Nat.zero_le n)
  rw [stirlingSeq_one,stirlingSeq,div_le_iff₀ (by positivity),sqrt_mul (by norm_num),
    power_form] at h
  refine h.trans ?_
  have he : 0 < √(2:ℝ) := by positivity
  calc
    _ = exp 1*√n*(n:ℝ)^n * exp (-n) := by field_simp
    _ ≤ _ := by gcongr; exact exp_one_lt_three.le

lemma factorial_lower (n : ℕ) :
    √n*(n:ℝ)^n * exp (-n) ≤ n.factorial := by
  have h := le_factorial_stirling n
  rw [power_form] at h
  refine le_trans ?_ h
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [two_le_pi]))

lemma pair_count {w x : ℝ} (hw : 0 ≤ w) (m : ℕ) (hx : x^2 = 2*m*w) :
    (((2*m).factorial):ℝ) * w^m ≤ 6 * m.factorial * 2^m * exp (-m) * x^(2*m) := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hs : √((2:ℝ)*m) ≤ 2*√m := by
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((sqrt_le_left (by norm_num)).mpr (by norm_num)) (by positivity)
  have hu := mul_le_mul_of_nonneg_right (factorial_upper (show 0 < 2*m by omega))
    (show 0 ≤ w^m by positivity)
  push_cast at hu
  refine hu.trans ?_
  rw [pow_mul x, hx]
  calc
    _ ≤ 3*(2*√m)*(2*(m:ℝ))^(2*m) * exp (-(2*m:ℝ)) * w^m := by gcongr
    _ = 6 * (√m*(m:ℝ)^m*exp (-m)) * 2^m * exp (-m) * (2*m*w)^m := by
      rw [show -(2*m:ℝ) = -(m:ℝ) + -(m:ℝ) by ring,exp_add,
        pow_mul' (2*(m:ℝ)),mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ _ := by gcongr; exact factorial_lower m

/-- Degree series with mark h on degree minus two. -/
def tilt (x h : ℝ) := exp (-2*h)*expo (x*exp h)

lemma tilt_nonneg {x : ℝ} (hx : 0 ≤ x) (h : ℝ) :
    0 ≤ tilt x h := mul_nonneg (exp_pos _).le (expo_nonneg (by positivity))

lemma interior_bound {w x : ℝ} {n m : ℕ} (hw : 0 < w) (hx : 0 ≤ x)
    (hxx : x^2 = 2*m*w) (h : ℝ) (C : Finset (Fin n)) :
    (legal C m).card * w^m * exp (h*(2*m-2*C.card)) ≤
      6 * exp (-m) * (tilt x h)^C.card *
        renewal (2*m+1) C.card (2*m) (x*exp h) := by
  let r := x*exp h
  have hr : 0 ≤ r := by unfold r; positivity
  have hx' : 0 < x^(2*m) := by
    by_cases hm : m = 0
    · simp [hm]
    rw [pow_mul,hxx]
    have hp := Nat.pos_of_ne_zero hm
    positivity
  have hb := word_bound hr C.card m
  rw [total_words] at hb
  have hp := pair_count hw.le m hxx
  have he := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (pow_nonneg (expo_nonneg hr) C.card) (renewal_nonneg hr (2*m+1) C.card (2*m)))
  have hw' := mul_le_mul_of_nonneg_right hb (show 0 ≤ w^m by positivity)
  have hc := hw'.trans (show ((2*m).factorial:ℝ) * (expo r)^C.card *
    renewal (2*m+1) C.card (2*m) r * w^m ≤ _ from le_trans (le_of_eq (by ring)) he)
  apply le_of_mul_le_mul_right _ (show 0 < m.factorial * (2:ℝ)^m * x^(2*m) by positivity)
  have h₀ := mul_le_mul_of_nonneg_right hc (exp_pos (-2*h*C.card)).le
  refine (le_of_eq ?_).trans (h₀.trans_eq ?_)
  · unfold r
    rw [mul_pow,← exp_natCast_mul,show h*(2*m-2*C.card) = ((2*m:ℕ):ℝ)*h + (-2*h*C.card)
      by push_cast;ring,exp_add]
    ring
  · unfold r tilt
    rw [mul_pow,← exp_natCast_mul,show -2*h*C.card = (C.card:ℝ)*(-2*h) by ring]
    ring

end

end CliqueSubdivisions.Forest
