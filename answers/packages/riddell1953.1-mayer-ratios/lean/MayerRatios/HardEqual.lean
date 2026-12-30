module

public import MayerRatios.RodEquality
public import MayerRatios.Boundary

@[expose] public section

namespace MayerRatios

open Finset MeasureTheory ShiftRoot
noncomputable section

namespace HardEqual

open PowerSeries Compare

/-- Equality in `eq:univode` from the rod equation. Here the pressure is `X * Q`. -/
lemma derivative_eq {U Q : ℝ⟦X⟧}
    (hQ : d⁄dX (X * Q) = U) (hU : 2 * U = 2 * Q + X * Q * U) :
    4 * d⁄dX U = 4 * (U * U) + X * (U * U * U) := by
  have h : 2 * d⁄dX Q = Q * U := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    rw [derivative.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one] at hQ
    linear_combination 2 * hQ + hU
  have h' := congrArg (derivative (R := ℝ)) hU
  rw [two_mul, two_mul, map_add, map_add, map_add, derivative.leibniz, smul_eq_mul,
    smul_eq_mul, hQ, ← two_mul (d⁄dX Q), h] at h'
  linear_combination (2 + X * U) * h' - (X * d⁄dX U + U) * hU

lemma rod_ode (n : ℕ) :
    convolution rod rod n + forward (convolution (convolution rod rod) rod) n / 4 =
      (n+1:ℝ)*rod (n+1) := by
  have hQ : d⁄dX (X * mk Abel.q) = mk rod := by
    apply PowerSeries.ext
    intro k
    rw [coeff_derivative, ← pow_one (X : ℝ⟦X⟧), coeff_X_pow_mul, coeff_mk, coeff_mk,
      Abel.q, div_mul_cancel₀ _ (by positivity)]
  have hU : 2 * mk rod = 2 * mk Abel.q + X * mk Abel.q * mk rod := by
    rw [mul_assoc X, series_mul, series_shift]
    apply PowerSeries.ext
    intro k
    rw [coeff_ofNat_mul, map_add, coeff_ofNat_mul, coeff_mk, coeff_mk, coeff_mk]
    have he : rooted (fun x : Space 1 => if |x 0| < 1 then (1:ℝ) else 0) = rod :=
      funext (hardRods zero_lt_one).2.2.1
    have h := rodRecursion zero_lt_one k
    rw [he] at h
    change rod k = Abel.q k + forward (convolution Abel.q rod) k / 2 at h
    linarith only [h]
  have h := congrArg (coeff n) (derivative_eq hQ hU)
  simp only [series_mul, series_shift, map_add, coeff_derivative, coeff_ofNat_mul,
    coeff_mk] at h
  linarith only [h]

/-- In the square term even a single strict coefficient contributes to the next order. -/
lemma strict_step {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {n : ℕ} (hn : rod n < rooted f n) : rod (n+1) < rooted f (n+1) := by
  let u := rooted f
  have h (j : ℕ) : rod j ≤ u j := rodBound hd hf j
  have hu (j : ℕ) : 0 ≤ u j := (rod_pos j).le.trans (h j)
  have hp (i j : ℕ) : rod i * rod j ≤ u i * u j :=
    mul_le_mul (h i) (h j) (rod_pos j).le (hu i)
  have h₂ : convolution rod rod n < convolution u u n := by
    refine sum_lt_sum (fun _ _ => hp _ _) ⟨n, by simp, ?_⟩
    exact (mul_lt_mul_of_pos_right hn (rod_pos _)).trans_le
      (mul_le_mul_of_nonneg_left (h _) (hu _))
  have h₃ : forward (convolution (convolution rod rod) rod) n ≤
      forward (convolution (convolution u u) u) n := by
    unfold forward
    split
    · exact le_rfl
    refine sum_le_sum fun i _ => mul_le_mul ?_ (h _) (rod_pos _).le ?_
    · exact sum_le_sum fun _ _ => hp _ _
    · exact sum_nonneg fun _ _ => mul_nonneg (hu _) (hu _)
  apply lt_of_mul_lt_mul_left (a := (n+1:ℝ)) _ (by positivity)
  rw [← rod_ode]
  exact (add_lt_add_of_lt_of_le h₂ (div_le_div_of_nonneg_right h₃ (by norm_num))).trans_le
    (MayerRatios.universalODE hd hf n)

end HardEqual

/-- A coefficient of any order beyond the rooted pair detects the rod extremizer. -/
theorem coefficientEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {n : ℕ} (hn : 2 ≤ n) :
    rooted f n = (n+1:ℝ)^n / (2^n * n.factorial) ↔
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0 := by
  constructor
  · intro he
    apply (rodEquality hd hf).1.mp
    by_contra h₂
    have hs : rod n < rooted f n := by
      clear he
      induction n, hn using Nat.le_induction with
      | base =>
        rw [show rod 2 = 9/8 by norm_num [rod, Nat.factorial]]
        exact lt_of_le_of_ne (initialGrowth hd hf).2.2 (Ne.symm h₂)
      | succ n _ ih => exact HardEqual.strict_step hd hf ih
    exact hs.ne' he
  · rintro ⟨rfl, he⟩
    have hm : 0 < mass f := hf.pos
    obtain ⟨hg, _, hc, _⟩ := hardRods (show 0 < mass f / 2 by positivity)
    rw [rooted_congr hf hg (he 0)]
    exact hc n

end
end MayerRatios
