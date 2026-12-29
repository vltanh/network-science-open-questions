module

public import FiberBound.Universal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open Real

lemma exp_remainder (v w : ℝ) (hv : v ≤ 0) (hw : w ≤ 0) :
    exp v - exp w - exp w * (v-w) ≤ (v-w)^2 := by
  have hr (a b : ℝ) : exp b * (a-b) ≤ exp a - exp b := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos b).le
    rw [← exp_add,add_sub_cancel] at h
    linarith
  have hl (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ a) : exp a - exp b ≤ a - b := by
    nlinarith [hr b a, mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr ha)) (sub_nonneg.mpr hb)]
  have hm : (exp v-exp w)*(v-w) ≤ (v-w)^2 := by
    rcases le_total w v with h|h
    · nlinarith [mul_le_mul_of_nonneg_right (hl v w hv h) (sub_nonneg.mpr h)]
    · nlinarith [mul_le_mul_of_nonneg_right (hl w v hw h) (sub_nonneg.mpr h)]
  nlinarith [hr w v]

lemma exp_square (u : ℝ) (hu : 0 ≤ u) : exp (-u)*u^2 ≤ 1 := by
  have h : u ≤ exp (u/2) := by
    have h' := add_one_le_exp (u/4)
    rw [show u/2 = u/4 + u/4 by ring,exp_add]
    nlinarith [sq_nonneg (u/4-1)]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,
    show u = u/2 + u/2 by ring]
  rw [exp_add]
  nlinarith

def jac (x : ℝ) := x / (2-x)

lemma jac_excess (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    jac y + 2*(x-y)/(2-y)^2 + (x-y)^2/4 ≤ jac x := by
  have hp : 0 < 2-y := by linarith
  have hq : 0 < 2-x := by linarith
  have h₁ : (2-y)^2 ≤ 4 := by nlinarith
  have h₂ : (2-x)*(2-y)^2 ≤ 8 := by nlinarith
  have he : jac x - jac y - 2*(x-y)/(2-y)^2 =
      2*(x-y)^2/((2-x)*(2-y)^2) := by
    unfold jac
    field_simp
    ring
  have h : (x-y)^2/4 ≤ 2*(x-y)^2/((2-x)*(2-y)^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (x-y))]
  linarith

def adjusted (u x : ℝ) := jac x - exp (-u)*exp (-u*(1-x))/4

lemma adjusted_tangent (u x y : ℝ) (hu : 0 ≤ u)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    adjusted u y + (2/(2-y)^2 - exp (-u)*exp (-u*(1-y))*u/4)*(x-y) ≤ adjusted u x := by
  have h₁ := exp_remainder (-u*(1-x)) (-u*(1-y)) (by nlinarith) (by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (-u)).le
  have h₃ := mul_le_mul_of_nonneg_right (exp_square u hu) (sq_nonneg (x-y))
  have h₄ := jac_excess x y hx hx' hy hy'
  unfold adjusted
  rw [sub_mul, div_mul_eq_mul_div]
  linarith only [h₂,h₃,h₄]

lemma adjusted_sum {G : Type} (S : Finset G) (x : G → ℝ) (u y : ℝ) (hu : 0 ≤ u)
    (hx : ∀ s ∈ S, 0 ≤ x s) (hx' : ∀ s ∈ S, x s ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hm : ∑ s ∈ S, x s = S.card*y) :
    S.card*jac y + exp (-u)*(1-S.card*exp (-u*(1-y)))/4 ≤
      (∑ s ∈ S, jac (x s)) + exp (-u)*(1-∑ s ∈ S, exp (-u*(1-x s)))/4 := by
  have h := sum_le_sum (s := S) (fun s hs => adjusted_tangent u (x s) y hu
    (hx s hs) (hx' s hs) hy hy')
  simp only [adjusted,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← sum_div,hm] at h
  linarith only [h]

end FiberBound
