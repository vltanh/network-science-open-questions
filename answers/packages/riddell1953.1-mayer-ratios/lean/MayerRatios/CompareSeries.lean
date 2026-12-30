module

public import MayerRatios.Cavity
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace MayerRatios.Compare

open PowerSeries
noncomputable section

variable {u v a l : ℕ → ℝ} {U V A L M : ℝ⟦X⟧}

lemma series_mul (u v : ℕ → ℝ) : mk u * mk v = mk (convolution u v) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, convolution]

lemma series_shift (u : ℕ → ℝ) : X * mk u = mk (forward u) := by
  apply PowerSeries.ext
  intro n
  rw [← pow_one (X : ℝ⟦X⟧), coeff_X_pow_mul']
  cases n <;> simp [forward]

lemma series_renewal (h : Renews v a u) : mk v = 1 + X * mk a * mk u := by
  rw [mul_assoc, series_mul, series_shift]
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_mk, coeff_one, coeff_mk]
  cases n with
  | zero => simp [h.1, forward]
  | succ n => simp [h.2, forward]

lemma series_logRate (h : LogRates v l) : d⁄dX (mk v) = mk l * mk v := by
  rw [series_mul]
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mk, coeff_mk, mul_comm, h n]

def Nonneg (U : ℝ⟦X⟧) := ∀ n, 0 ≤ coeff n U

lemma nonneg_mk (h : ∀ n, 0 ≤ u n) : Nonneg (mk u) := by
  intro n
  rw [coeff_mk]
  exact h n

lemma Nonneg.add (hu : Nonneg U) (hv : Nonneg V) : Nonneg (U + V) := by
  intro n
  rw [map_add]
  exact add_nonneg (hu n) (hv n)

lemma Nonneg.mul (hu : Nonneg U) (hv : Nonneg V) : Nonneg (U * V) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hu _) (hv _)

lemma Nonneg.twice (hu : Nonneg U) : Nonneg (2 * U) := by
  rw [two_mul]
  exact hu.add hu

lemma nonneg_one : Nonneg 1 := by
  intro n
  rw [coeff_one]
  split <;> norm_num

lemma nonneg_X : Nonneg X := by
  intro n
  rw [coeff_X]
  split <;> norm_num

lemma Nonneg.deriv (hu : Nonneg U) : Nonneg (d⁄dX U) := by
  intro n
  rw [coeff_derivative]
  exact mul_nonneg (hu _) (by positivity)

lemma Nonneg.half (hu : Nonneg U) (h : coeff 0 U = 1/2) : Nonneg (2 * U - 1) := by
  intro n
  rw [map_sub, coeff_ofNat_mul, coeff_one]
  split
  · subst n
    rw [h]
    norm_num
  rw [sub_zero]
  exact mul_nonneg (by norm_num) (hu _)

/-- Eliminate the logarithmic derivatives without dividing by either series. -/
lemma derivative_identity
    (hV : V = 1 + X * A * U)
    (hl : d⁄dX U = L * U) (hm : d⁄dX V = M * V) :
    d⁄dX U = U * V * (L - M) + U * U * d⁄dX (X * A) := by
  have hmv : M * V = X * A * d⁄dX U + U * d⁄dX (X * A) := by
    rw [← hm, hV, map_add, derivative_one, zero_add, derivative.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    d⁄dX U = V * d⁄dX U - U * (M * V) + U * U * d⁄dX (X * A) := by
      rw [hmv, hV]
      ring
    _ = _ := by rw [hl]; ring

/-- A sum of products of nonnegative series certifies the coefficient inequality. -/
lemma residual_identity
    (hV : V = 1 + X * A * U)
    (hl : d⁄dX U = L * U) (hm : d⁄dX V = M * V) :
    4 * d⁄dX U - 4 * (U * U) - X * (U * U * U) =
      2 * (U * V * (2 * (L - M) - U)) + X * (U * U * U) * (2 * A - 1) +
      2 * (U * U * (2 * d⁄dX (X * A) - 1)) := by
  rw [derivative_identity hV hl hm, hV]
  ring

lemma residual_nonneg
    (hu : Nonneg U) (ha : Nonneg A) (ha₀ : coeff 0 A = 1/2)
    (hV : V = 1 + X * A * U)
    (hl : d⁄dX U = L * U) (hm : d⁄dX V = M * V)
    (hd : Nonneg (2 * (L - M) - U)) :
    Nonneg (4 * d⁄dX U - 4 * (U * U) - X * (U * U * U)) := by
  have hv : Nonneg V := hV.symm ▸ nonneg_one.add ((nonneg_X.mul ha).mul hu)
  have h₀ : coeff 0 (d⁄dX (X * A)) = 1/2 := by
    rw [coeff_derivative, ← pow_one (X : ℝ⟦X⟧), coeff_X_pow_mul, ha₀]
    norm_num
  rw [residual_identity hV hl hm]
  exact ((((hu.mul hv).mul hd).twice).add ((nonneg_X.mul ((hu.mul hu).mul hu)).mul
    (ha.half ha₀))).add (((hu.mul hu).mul ((nonneg_X.mul ha).deriv.half h₀)).twice)

end
end MayerRatios.Compare
