module

public import MarkedSkeleton.Regroup

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace MarkedSkeleton


open PowerSeries

@[simp] lemma shifted_zero : shifted 0 = 1 := by
  simp [shifted, coeff_zero_eq_constantCoeff, constantCoeff_inv]

lemma convolution {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range (m+1), shifted i / ((m-i : ℕ)+1 : ℚ) = 0 := by
  have h := congrArg (coeff m) packet_inv
  rw [coeff_mul, coeff_one, ite_eq_right_iff.mpr (fun he => (hm.ne' he).elim),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i packet⁻¹ * coeff j packet)] at h
  rw [← mul_zero ((-1 : ℚ)^m), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmi := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (-1 : ℚ)^m * (-1)^(m-i) = (-1)^i := by
    rw [← pow_add, show m+(m-i) = i + 2*(m-i) from by omega, pow_add, pow_mul]
    norm_num
  unfold shifted
  rw [show coeff (m-i) packet = (-1 : ℚ)^(m-i) / ((m-i : ℕ)+1 : ℚ)
        from coeff_mk _ _, ← he]
  ring

lemma shifted_one : shifted 1 = -(1/2) := by
  have h := convolution (m := 1) (by decide)
  norm_num [sum_range_succ] at h
  linarith

lemma next_shifted {m : ℕ} (hm : 0 < m) :
    shifted (m+1) = ∑ i ∈ range (m+1),
      shifted i * (i / ((m+2 : ℚ) * ((m-i : ℕ)+1 : ℚ) * ((m-i : ℕ)+2 : ℚ))) := by
  have h := convolution (m := m+1) (by omega)
  rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_add, div_one] at h
  have h₀ := convolution hm
  calc
    _ = (m+1 : ℚ) / (m+2) *
          (∑ i ∈ range (m+1), shifted i / ((m-i : ℕ)+1 : ℚ)) -
          (∑ i ∈ range (m+1), shifted i / ((m+1-i : ℕ)+1 : ℚ)) := by
      rw [h₀, mul_zero]
      linarith
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmi := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show m+1-i = (m-i)+1 from by omega, Nat.cast_add, Nat.cast_one]
      field_simp
      rw [Nat.cast_sub hmi]
      ring

/-- The nonconstant coefficients of the reciprocal alternate strictly. See `lem:alternating`. -/
theorem alternating {m : ℕ} (hm : 0 < m) : shifted m < 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases h : m = 0
      · subst m
        rw [shifted_one]
        norm_num
      rw [next_shifted (by omega)]
      apply Finset.sum_neg'
      · intro i hi
        rw [mem_range] at hi
        by_cases hi' : i = 0
        · simp [hi']
        exact mul_nonpos_of_nonpos_of_nonneg (ih i hi (by omega)).le (by positivity)
      · refine ⟨1, mem_range.mpr (by omega), ?_⟩
        exact mul_neg_of_neg_of_pos (ih 1 (by omega) (by decide)) (by positivity)

end MarkedSkeleton
