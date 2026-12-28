module

public import SelectiveCoefficients.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveCoefficients

/-- Bound a binomial factor by a geometric one. See `lem:binomial`. -/
theorem geometricBinomial (b η : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (N h j : ℕ) (hj : N ≤ j) :
    b^N * η^h * (j.choose h : ℝ) ≤ (b*(1+η))^j := by
  have hb0 : 0 ≤ b := by linarith
  rw [mul_pow]
  by_cases hh : h ≤ j
  · have h1 : η^h * (j.choose h : ℝ) ≤ (1+η)^j := by
      rw [add_comm, add_pow]
      have hd : h ∈ range (j+1) := mem_range.mpr (by omega)
      simpa only [one_pow, mul_one] using single_le_sum
        (f := fun k => η^k * 1^(j-k) * (j.choose k : ℝ)) (fun _ _ => by positivity) hd
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hb hj) h1 (by positivity) (by positivity)
  simp only [Nat.choose_eq_zero_of_lt (not_le.mp hh), Nat.cast_zero, mul_zero]
  positivity

/-- Give a truncation certificate for each Taylor coefficient at one. See `thm:certificate`. -/
theorem certificate (a : ℕ → ℝ) (b η M : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (ha : majorant a (b*(1+η)) M) (N h : ℕ) :
    |moment a h - ∑ j ∈ range N, a j * (j.choose h : ℝ)| ≤ M / (b^N * η^h) := by
  let f (j : ℕ) := a j * (j.choose h : ℝ)
  let g (j : ℕ) := |a j| * (b * (1 + η))^j
  let c := b^N * η^h
  have hb0 : 0 < b := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hg : HasSum g M := ha
  have htail := (summable_nat_add_iff N).mpr hg.summable
  have hbound (j : ℕ) : ‖f (j+N)‖ ≤ g (j+N) / c := by
    rw [Real.norm_eq_abs, le_div_iff₀ hc]
    unfold f c g
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ((j+N).choose h) : (0:ℝ) ≤ _)]
    rw [mul_assoc, mul_comm _ (b^N * η^h)]
    exact mul_le_mul_of_nonneg_left (geometricBinomial b η hb he N h _ (by omega))
      (abs_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound (htail.div_const c)
  have ht : Summable f := (summable_nat_add_iff N).mp hs.of_norm
  have hle : (∑' j : ℕ, g (j+N)) ≤ M := by
    have h0 : 0 ≤ ∑ j ∈ range N, g j := sum_nonneg fun j _ => by unfold g; positivity
    rw [← hg.tsum_eq, ← hg.summable.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left h0
  change |(∑' j : ℕ, f j) - ∑ j ∈ range N, f j| ≤ M / c
  rw [← ht.sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hbound
    (htail.div_const c)).trans ?_)
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hle hc.le

end SelectiveCoefficients
