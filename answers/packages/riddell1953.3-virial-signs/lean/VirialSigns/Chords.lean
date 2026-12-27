module

public import VirialSigns.Defs

/-! An algebraic bound on the diameter contraction used for separated pairs. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

private def chordNumerator (t : ℝ) :=
  256*((4-t^2)^2 + 3)*(2+t) - 205*(2-t)^3*(4+t)^2

private def chordPolynomial (t : ℝ) :=
  1024^2*(4-t^2)*(2+t)^2 - chordNumerator t ^ 2

set_option maxHeartbeats 1800000 in
private theorem lower_segment (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ 4/3) :
    0 ≤ chordPolynomial t := by
  let u := 3*t-3
  let v := 4-3*t
  have hu : 0 ≤ u := by dsimp [u]; linarith only [h₁]
  have hv : 0 ≤ v := by dsimp [v]; linarith only [h₂]
  have h : (3:ℝ)^10 * chordPolynomial t =
      683508177279*u^0*v^10 +
      5678608249404*u^1*v^9 +
      20641031367588*u^2*v^8 +
      43103446461216*u^3*v^7 +
      57055439240208*u^4*v^6 +
      49799927203776*u^5*v^5 +
      28890828010944*u^6*v^4 +
      10967818383360*u^7*v^3 +
      2621585350656*u^8*v^2 +
      367751331840*u^9*v^1 +
      25159270400*u^10*v^0 := by
    dsimp [chordPolynomial, chordNumerator, u, v]
    ring
  apply nonneg_of_mul_nonneg_right (a := (3:ℝ)^10)
  · rw [h]
    positivity
  · positivity

set_option maxHeartbeats 1800000 in
private theorem upper_segment (t : ℝ) (h₁ : 4/3 ≤ t) (h₂ : t ≤ 7/4) :
    0 ≤ chordPolynomial t := by
  let u := 12*t-16
  let v := 21-12*t
  have hu : 0 ≤ u := by dsimp [u]; linarith only [h₁]
  have hv : 0 ≤ v := by dsimp [v]; linarith only [h₂]
  have h : (60:ℝ)^10 * chordPolynomial t =
      26381407118950400*u^0*v^10 +
      111562634507059200*u^1*v^9 +
      544334477996851200*u^2*v^8 +
      3063724271625830400*u^3*v^7 +
      9812699902476288000*u^4*v^6 +
      17717872011101798400*u^5*v^5 +
      19051927962271027200*u^6*v^4 +
      12323555970752563200*u^7*v^3 +
      4571998436862158400*u^8*v^2 +
      836150116463190000*u^9*v^1 +
      45520742324775375*u^10*v^0 := by
    dsimp [chordPolynomial, chordNumerator, u, v]
    ring
  apply nonneg_of_mul_nonneg_right (a := (60:ℝ)^10)
  · rw [h]
    positivity
  · positivity

/-- The dimensionless chord tail after contracting the unit lens. -/
theorem chord_ratio (t : ℝ) (h₁ : 1 ≤ t) (h₂ : t ≤ Real.sqrt 3) :
    0.01849*((4-t^2)^3 - 4*(4-t^2)*Real.sqrt (4-t^2) + 3*(4-t^2)) ≤
      (3/4)*(12-4*Real.sqrt 3)*((2-t)^2*(4+t)/16)^2 := by
  have h₃ : Real.sqrt 3 ≤ 1.733 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have ht : t ≤ 7/4 := by linarith only [h₂,h₃]
  have ht₀ : 0 ≤ 4-t^2 := by nlinarith only [h₁,ht]
  have hq : 0 ≤ chordPolynomial t := by
    rcases le_total t (4/3) with h | h
    · exact lower_segment t h₁ h
    · exact upper_segment t h ht
  have hp : 0 < 2+t := by linarith only [h₁]
  have hN : chordNumerator t ≤ 1024 * Real.sqrt (4-t^2) * (2+t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ht₀]
    exact sub_nonneg.mp hq
  have hC : (4-t^2)^3 - 4*(4-t^2)*Real.sqrt (4-t^2) + 3*(4-t^2) ≤
      205*((2-t)^2*(4+t)/16)^2 := by
    apply le_of_mul_le_mul_left _ hp
    unfold chordNumerator at hN
    have := mul_le_mul_of_nonneg_left hN ht₀
    linarith only [this]
  refine le_trans (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 0.01849)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₃]) (sq_nonneg _)

end

end VirialSigns
