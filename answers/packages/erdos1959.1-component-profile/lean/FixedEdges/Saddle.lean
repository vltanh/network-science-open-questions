module

public import FixedEdges.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebra of the supercritical saddle. -/

public noncomputable section
open Real
namespace FixedEdges

variable {q d : ℝ}

/-- Zero exponential cost at the central order and edge count. -/
theorem center (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    exponent d (1-q) (d/2*(1-q^2)) q = 0 := by
  have hd₀ : 0 < d := by linarith
  have hp := sub_pos.mpr hq'
  have hs : 0 < 1+q := by positivity
  have hz : 0 < d/2 := by positivity
  have he : 1-q^2 = (1-q)*(1+q) := by ring
  simp only [exponent, sub_sub_cancel, show d/2 - d/2*(1-q^2) = d/2*q^2 by ring, rate]
  simp only [he, log_div hp.ne' hs.ne', log_mul hp.ne' hs.ne', log_mul hz.ne' (pow_pos hq 2).ne',
    log_mul hz.ne' (mul_pos hp hs).ne', log_pow, hr]
  field_simp
  ring

/-- Vanishing first derivatives at the center. -/
theorem stationary (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let f := (1/2 : ℝ)*log ((1-q)/(1+q))
    log (q/(1-q)) + a - d*q - rate a q + a*f = 0 ∧
    log (q^2/((1-q)*(1+q))) + 2*log ((1-q)/q) - 2*f = 0 := by
  have hp := sub_pos.mpr hq'
  have hs : 0 < 1+q := by positivity
  simp only [rate, log_div hq.ne' hp.ne', log_div hp.ne' hq.ne',
    log_div hp.ne' hs.ne', log_div (pow_pos hq 2).ne' (mul_pos hp hs).ne',
    log_mul hp.ne' hs.ne', log_pow, hr]
  constructor
  · field_simp
    ring
  · ring

set_option maxHeartbeats 1200000 in
/-- The Hessian is the inverse of the displayed covariance. -/
theorem inverse_entries (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    j₁₁ d q = normalizer d q * v₂₂ d q ∧
    j₁₂ d q = -normalizer d q * v₁₂ d q ∧
    j₂₂ d q = normalizer d q * v₁₁ d q := by
  have hd₀ : 0 < d := by linarith
  have hp := sub_pos.mpr hq'
  have hs : 0 < 1+q := by positivity
  have ht := sub_pos.mpr (saddle_signs hq hq' hr).2.1
  have hu : 0 < 1+q-2*(d*q) := by linarith [(saddle_signs hq hq' hr).1]
  simp only [j₁₁, j₁₂, j₂₂, normalizer, v₁₁, v₁₂, v₂₂]
  generalize hu' : 1+q-2*(d*q) = u at hu ⊢
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [← hu'] <;> ring

/-- Positive determinant with the Gaussian normalization. -/
theorem determinant (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < normalizer d q ∧
    j₁₁ d q * j₂₂ d q - (j₁₂ d q)^2 = normalizer d q := by
  have hd₀ : 0 < d := by linarith
  have hp := sub_pos.mpr hq'
  have ht := sub_pos.mpr (saddle_signs hq hq' hr).2.1
  have hu : 0 < 1+q-2*(d*q) := by linarith [(saddle_signs hq hq' hr).1]
  obtain ⟨ha, hb, hc⟩ := inverse_entries hd hq hq' hr
  constructor
  · unfold normalizer
    positivity
  · rw [ha, hb, hc]
    unfold normalizer v₁₁ v₁₂ v₂₂
    generalize hu' : 1+q-2*(d*q) = u at hu ⊢
    field_simp
    rw [← hu']
    ring

/-- Strict positivity of the quadratic form away from the origin. -/
theorem definite (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q))
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < j₁₁ d q * x^2 + 2*j₁₂ d q*x*y + j₂₂ d q * y^2 := by
  have hd₀ : 0 < d := by linarith
  have hp := sub_pos.mpr hq'
  have hu : 0 < 1+q-2*(d*q) := by linarith [(saddle_signs hq hq' hr).1]
  have hc : 0 < j₂₂ d q := by
    simp only [j₂₂]
    generalize hu' : 1+q-2*(d*q) = u at hu ⊢
    positivity
  obtain ⟨hn, he⟩ := determinant hd hq hq' hr
  apply pos_of_mul_pos_right _ hc.le
  rw [show j₂₂ d q * (j₁₁ d q*x^2 + 2*j₁₂ d q*x*y + j₂₂ d q*y^2) =
    (j₁₁ d q * j₂₂ d q - (j₁₂ d q)^2) * x^2 + (j₁₂ d q*x + j₂₂ d q*y)^2 by ring, he]
  by_cases hx : x = 0
  · have hy := hne.resolve_left (not_not.mpr hx)
    rw [hx, mul_zero, zero_add]
    positivity
  · positivity

/-- The combinatorial prefactor agrees with the curvature normalization. -/
theorem prefactor (hd : 1 < d) (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    let a := d*(1+q)
    let t := d*q
    let y := d/2*(1-q^2)
    let h := fun z : ℝ => z/2 + z^2/4
    (2*a*q+a^2*q)/(2*(1+q)) + h d - h a - h t = 0 ∧
    (d/2)/((1-q)*q*y*(d/2-y)) * (1+q-a*q)^2/((1+q)^2-2*a*q) = normalizer d q := by
  have hd₀ : 0 < d := by linarith
  have hp := sub_pos.mpr hq'
  have hs : 0 < 1+q := by positivity
  have hu : 0 < 1+q-2*(d*q) := by linarith [(saddle_signs hq hq' hr).1]
  constructor
  · field_simp
    ring
  · dsimp only [normalizer]
    rw [show (1+q)^2 - 2*(d*(1+q))*q = (1+q)*(1+q-2*(d*q)) by ring,
        show d/2-d/2*(1-q^2) = d/2*q^2 by ring, show 1-q^2 = (1-q)*(1+q) by ring]
    generalize hu' : 1+q-2*(d*q) = u at hu ⊢
    field_simp

end FixedEdges
