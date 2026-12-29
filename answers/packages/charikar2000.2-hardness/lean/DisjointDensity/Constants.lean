module

public import DisjointDensity.ParityDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

private theorem root_bounds :
    3162/1000 < Real.sqrt 10 ∧ Real.sqrt 10 < 31623/10000 := by
  constructor
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num), Real.sqrt_nonneg 10]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]

/-- Below the matching threshold a triangle profile beats the balanced score.
See `lem:triangle`. -/
theorem triangle (μ : ℝ) (hμ : μ < coeff) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧
      (2/(1+t) + 1/2 + μ) * Real.sqrt t < 1 + t/(1+t) + μ := by
  obtain ⟨h₁,h₂⟩ := root_bounds
  let y := (Real.sqrt 10 + 1) / 3
  have hy : 1 < y := by unfold y; linarith
  have hy' : y < 7/5 := by unfold y; linarith
  refine ⟨y^2, by nlinarith, by nlinarith, ?_⟩
  have h : (2/(1+y^2) + 1/2 + coeff) * y = 1 + y^2/(1+y^2) + coeff := by
    have hpos : 0 < 1+y^2 := by positivity
    field_simp
    unfold coeff y
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
    linarith only [hs, congrArg (· * Real.sqrt 10) hs, congrArg (· * (Real.sqrt 10)^2) hs]
  rw [Real.sqrt_sq (by linarith : 0 ≤ y)]
  linarith only [h, mul_pos (sub_pos.mpr hμ) (sub_pos.mpr hy)]

/-- Optimal local cut values of the parity gadgets. See `lem:parity`. -/
theorem parity (r a b c : Bool) :
    parityCost r a b c = 14 + (if r then 2 else 0) +
      (if (a ^^ b ^^ c) = r then 2 else 0) := by
  cases r <;> cases a <;> cases b <;> cases c <;> decide +kernel

/-- The limiting ratios and the expansion bound. See `lem:ratios`. -/
theorem ratios :
    let offset := 1/2 + coeff
    (16/21 + offset)/(17/21 + offset) =
      (43 + 21*Real.sqrt 10)/(47 + 21*Real.sqrt 10) ∧
    (16/21 + offset)/(17/21 + offset) < 219/227 ∧
    (3/4 + offset)/((1+1/Real.sqrt 2)/2 + offset) < 463/500 ∧
    (1 + coeff)/(2 + coeff) < 51/100 := by
  obtain ⟨h₁,h₂⟩ := root_bounds
  have hp : 0 < coeff := by unfold coeff; linarith
  have ht : 707/1000 < 1/Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    unfold coeff
    ring
  · rw [div_lt_iff₀ (by positivity)]
    unfold coeff
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    unfold coeff
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    unfold coeff
    linarith

end DisjointDensity
