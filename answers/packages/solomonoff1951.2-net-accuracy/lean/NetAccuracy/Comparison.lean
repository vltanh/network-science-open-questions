module

public import NetAccuracy.Lower
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare a proposed reachable fraction with the fixed-point curve. -/

public section

namespace NetAccuracy

open Finset Real

variable {a x y δ : ℝ} {n : ℕ}

/-- Strict decrease of the ratio of the fixed-point curve to its argument. -/
lemma ratio (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    x*(1 - exp (-a*y)) < y*(1 - exp (-a*x)) := by
  have hy := hx.trans hxy
  have ht := div_pos hx hy
  have hu := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have he := strictConvexOn_exp.2 (Set.mem_univ (-a*y)) (Set.mem_univ 0)
    (mul_ne_zero (neg_ne_zero.mpr ha.ne') hy.ne') ht hu (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at he
  rw [show x/y*(-a*y) = -a*x by field_simp] at he
  field_simp at he
  rw [neg_mul, neg_mul]
  linarith

variable [NeZero n]

private lemma occupancy_lower (b : ℕ) :
    (n : ℝ) * (1 - exp (-(b : ℝ) / (n+1))) ≤ occupancy n b := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  rw [← Real.exp_log (pow_pos avoid_pos _), Real.exp_le_exp, Real.log_pow]
  have he := Real.log_le_sub_one_of_pos (avoid_pos (n := n))
  rw [show avoid n - 1 = -1/((n : ℝ)+1) by unfold avoid; field_simp; ring] at he
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq
  ring

/-- Checking the margin at the right endpoint suffices for the whole interval. -/
lemma margin (K R : ℕ) (hK : 2 ≤ K) (hx : 0 < x) (ha : δ < a)
    (hR : (R : ℝ) ≤ x*((n : ℝ)+1))
    (h : (1+2*δ)*x ≤ avoid n * (1-exp (-(a-δ)*x))) :
    Margin n K R a δ := by
  intro j hj b hb
  let N := (n : ℝ)+1
  have hp : 0 < N := by unfold N; positivity
  have hq : 0 < (j : ℝ) := by
    exact_mod_cast (show 0 < j by have := mem_Icc.mp hj; omega)
  have hu : (j : ℝ)/N ≤ x := (div_le_iff₀ hp).mpr
    ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hR)
  have hh : ((j : ℝ)/N) * (1-exp (-(a-δ)*x)) ≤
      x * (1-exp (-(a-δ)*(j/N))) := by
    rcases hu.eq_or_lt with he | he
    · rw [he]
    exact (ratio (sub_pos.mpr ha) (div_pos hq hp) he).le
  have hb' : exp (-(b : ℝ)/N) ≤ exp (-(a-δ)*(j/N)) := by
    rw [Real.exp_le_exp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  apply le_trans _ (occupancy_lower b)
  apply (mul_le_mul_iff_right₀ hx).mp
  calc
    _ = ((1+2*δ)*x)*j := by ring
    _ ≤ (avoid n * (1-exp (-(a-δ)*x))) * j := mul_le_mul_of_nonneg_right h hq.le
    _ = (n : ℝ) * ((j/N)*(1-exp (-(a-δ)*x))) := by unfold avoid N; ring
    _ ≤ (n : ℝ) * (x * (1-exp (-(a-δ)*(j/N)))) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (x * (1-exp (-(b : ℝ)/N))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hb' _) hx.le)
        (Nat.cast_nonneg _)
    _ = _ := by unfold N; ring

lemma update_bound (ha : 0 ≤ a) (hx : 0 < x)
    (h : 1-x ≤ avoid n * exp (-(a/avoid n)*x)) :
    update n a (x*((n : ℝ)+1)) ≤ x*((n : ℝ)+1) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (avoid_pos (n := n)))
  rw [Real.log_inv, show (avoid n)⁻¹ - 1 = 1/(n : ℝ) by unfold avoid; field_simp; ring] at he
  have hg : exp (-(a/avoid n)*x) ≤ exp (log (avoid n)*(a*(x*((n : ℝ)+1)))) := by
    rw [Real.exp_le_exp, show -(a/avoid n)*x = -(1/(n : ℝ))*(a*(x*((n : ℝ)+1)))
      by unfold avoid; field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm := h.trans (mul_le_mul_of_nonneg_left hg avoid_pos.le)
  unfold avoid at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hm
  unfold update avoid
  linarith

/-- A fraction above the update bounds the true mean fraction at all depths. -/
lemma fraction_upper (d : Fin (n+1) → ℕ) (t : ℕ) (hx : 0 < x)
    (h1 : 1/((n : ℝ)+1) ≤ x)
    (h : 1-x ≤ avoid n * exp (-(density d/avoid n)*x)) :
    mean d t / ((n : ℝ)+1) ≤ x := by
  rw [div_le_iff₀ (by positivity)]
  induction t with
  | zero =>
    rw [mean_zero]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mp h1
  | succ t ih =>
    apply (step_upper d t).trans
    apply le_trans _ (update_bound (density_nonneg d) hx h)
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left ih (density_nonneg d))
      (Real.log_neg avoid_pos (avoid_lt_one _)).le

end NetAccuracy
