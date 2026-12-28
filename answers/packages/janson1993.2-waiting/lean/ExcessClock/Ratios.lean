module

public import ExcessClock.Defs

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


lemma clean_pos (k : ℕ) : 0 < clean k := by
  induction k with
  | zero => norm_num [clean]
  | succ k ih =>
    rw [clean]
    positivity

/-- Exact initial conditions and successive ratios of the history weights. See `lem:ratios`. -/
theorem ratios :
    ratio 0 = 1 ∧ ratio 1 = 1 ∧
    ∀ j : ℕ, ratio (j+2) =
      ratio (j+1) * ((j+1 : ℝ)*(j+2 : ℝ)) / ((j+1 : ℝ)*(j+2 : ℝ)+5/36) := by
  refine ⟨by norm_num [ratio, live, clean], by norm_num [ratio, live, clean], ?_⟩
  intro j
  unfold ratio
  rw [live, clean]
  push_cast
  have he := clean_pos (j+1)
  field_simp
  ring

lemma euler_identity (n : ℕ) :
    ratio (n+1) * ∏ i ∈ range n, (1 - (1/6 : ℝ)^2 / (i+1 : ℝ)^2) =
      5/6 * ((n+1 : ℝ)/(n+5/6 : ℝ)) := by
  induction n with
  | zero => norm_num [ratios.2.1]
  | succ n ih =>
    rw [prod_range_succ, ratios.2.2 n]
    push_cast
    rw [show ∀ a b c d e : ℝ, a * b / c * (d * e) = a * d * (b * e / c) by
          intros; ring, ih]
    field_simp
    ring

/-- Euler's sine product gives the mass at infinity. See `lem:mass`. -/
theorem massLimit : Tendsto ratio atTop (𝓝 q) := by
  have hs := Real.tendsto_euler_sin_prod (1/6)
  rw [show π * (1/6) = π / 6 by ring, Real.sin_pi_div_six] at hs
  have hi : Tendsto (fun n : ℕ => (n+5/6 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ha := ((hi.const_mul (1/6)).const_add 1).const_mul (π/6 * (5/6))
  have hd := ha.div hs (by norm_num)
  rw [show π/6*(5/6) * (1 + 1/6 * 0) / (1/2) = q by unfold q; ring] at hd
  refine (tendsto_add_atTop_iff_nat 1).mp (hd.congr fun n => ?_)
  simp only [Pi.div_apply]
  have hp : 0 < π/6 * ∏ i ∈ range n, (1 - (1/6 : ℝ)^2 / (i+1 : ℝ)^2) := by
    refine mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  rw [div_eq_iff hp.ne', mul_left_comm (ratio _) _ _, euler_identity]
  field_simp
  ring

end ExcessClock
