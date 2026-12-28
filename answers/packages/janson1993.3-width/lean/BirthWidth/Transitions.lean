module

public import BirthWidth.Defs

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

namespace BirthWidth


/-- Weight of all growth and ordered merger choices. See `lem:idle`. -/
theorem idle {ι : Type} [Fintype ι] (x : ι → ℝ) :
    ∑ i, rate (x i) + (∑ i, ∑ j, if i = j then 0 else x i * x j) = rate (∑ i, x i) := by
  have split (i : ι) : (∑ j, if i = j then 0 else x i * x j) =
      x i * ∑ j, x j - x i * x i := by
    rw [mul_sum, ← sum_erase_add univ (fun j => x i * x j) (mem_univ i), add_sub_cancel_right,
      ← sum_erase_add univ (fun j => if i = j then 0 else x i * x j) (mem_univ i)]
    simp only [ite_true, add_zero]
    apply sum_congr rfl
    intro j hj
    simp [(ne_of_mem_erase hj).symm]
  simp_rw [split, rate, mul_add, mul_one]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul]
  ring

lemma euler_identity (n : ℕ) :
    quiet n * ∏ i ∈ range n, (1 - (1/6 : ℝ)^2 / (i+1 : ℝ)^2) =
      5/6 * ((n+1 : ℝ)/(n+5/6 : ℝ)) := by
  induction n with
  | zero => norm_num [quiet]
  | succ n ih =>
    unfold quiet at *
    rw [prod_range_succ, prod_range_succ, mul_mul_mul_comm, ih]
    push_cast
    unfold rate alpha
    field_simp
    ring

/-- Euler product for the probability of a single birth. See `lem:quiet`. -/
theorem quietLimit : Tendsto quiet atTop (𝓝 q) := by
  have hs := Real.tendsto_euler_sin_prod (1/6)
  rw [show π * (1/6) = π / 6 by ring, Real.sin_pi_div_six] at hs
  have hi : Tendsto (fun n : ℕ => (n+5/6 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ha := ((hi.const_mul (1/6)).const_add 1).const_mul (π/6 * (5/6))
  have hd := ha.div hs (by norm_num)
  rw [show π/6*(5/6) * (1 + 1/6 * 0) / (1/2) = q by unfold q; ring] at hd
  refine hd.congr fun n => ?_
  simp only [Pi.div_apply]
  have hp : 0 < π/6 * ∏ i ∈ range n, (1 - (1/6 : ℝ)^2 / (i+1 : ℝ)^2) := by
    refine mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  rw [div_eq_iff hp.ne', mul_left_comm (quiet _) _ _, euler_identity]
  field_simp
  ring

end BirthWidth
