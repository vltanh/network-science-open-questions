module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts

/-- The log-determinant deficit at a positive eigenvalue. -/
noncomputable def defect (x : ℝ) := x - 1 - Real.log x

lemma defect_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ defect x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

private lemma mono_Ioi {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hn : ∀ x, 0 < x → 0 ≤ g x) : MonotoneOn f (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  exact fun x hx => hn x (interior_subset hx)

private lemma mono_product :
    MonotoneOn (fun x : ℝ => x^2 - 1 - 2 * x * Real.log x) (Set.Ioi 0) := by
  apply mono_Ioi (g := fun x => 2 * defect x) _ (fun _ hx => mul_nonneg (by norm_num) (defect_nonneg hx))
  intro x hx
  have h := (((hasDerivAt_id' x).pow 2).sub_const 1).sub
    (((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_log hx.ne'))
  convert h using 1
  simp only [defect]
  field_simp
  ring

private lemma mono_plain :
    MonotoneOn (fun x : ℝ => (x - 1)^2 - 2 * (x - 1 - Real.log x)) (Set.Ioi 0) := by
  apply mono_Ioi (g := fun x => 2 * (x-1)^2 / x) _ (fun _ hx => by positivity)
  intro x hx
  have h := ((((hasDerivAt_id' x).sub_const 1).pow 2)).sub
    ((((hasDerivAt_id' x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')).const_mul 2)
  convert h using 1
  field_simp
  ring

theorem defect_bounds {x : ℝ} (hx : 0 < x) :
    (x-1)^2 ≤ 2 * max 1 x * defect x ∧ 2 * min 1 x * defect x ≤ (x-1)^2 := by
  have ho : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  rcases le_total x 1 with h|h
  · have ha := mono_product hx ho h
    have hb := mono_plain hx ho h
    simp only [Real.log_one] at ha hb
    rw [min_eq_right h,max_eq_left h,defect]
    constructor <;> linarith
  have ha := mono_product ho hx h
  have hb := mono_plain ho hx h
  simp only [Real.log_one] at ha hb
  rw [min_eq_left h,max_eq_right h,defect]
  constructor <;> linarith

lemma below_threshold {x : ℝ} (hx : 0 < x) (hf : defect x < 1 / 12) :
    (x-1)^2 ≤ 3 * defect x := by
  have hd := (defect_bounds hx).1
  rcases le_total x (3/2) with h|h
  · have hm : max 1 x ≤ 3/2 := max_le (by norm_num) h
    nlinarith [mul_le_mul_of_nonneg_right hm (defect_nonneg hx)]
  rw [max_eq_right (by linarith : 1 ≤ x)] at hd
  nlinarith [sq_nonneg (x - 3/2)]

lemma above_floor {x : ℝ} (h : 3/4 ≤ x) :
    defect x ≤ 2/3 * (x-1)^2 := by
  have hx : 0 < x := by linarith
  have hd := (defect_bounds hx).2
  have hm : 3/4 ≤ min 1 x := le_min (by norm_num) h
  nlinarith [mul_le_mul_of_nonneg_right hm (defect_nonneg hx)]

end TreeCounts
