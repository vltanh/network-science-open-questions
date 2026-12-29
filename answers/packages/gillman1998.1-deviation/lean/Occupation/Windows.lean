module

public import Occupation.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Occupation

variable {V : Type}

/-- Transfer a central window of an exponential tilt. See `thm:window`. -/
theorem window {X : Type} [Fintype X] (p q T : X → ℝ) (E : Set X) (s L m r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∑ i, q i = 1)
    (ht : ∀ i, q i = p i * Real.exp (s * T i - L))
    (hs : 0 ≤ s) (hr : 0 < r) (he : ∀ i, m - r < T i → i ∈ E) :
    Real.exp (L - s * (m + r)) * (1 - ∑ i, q i * ((T i - m) / r) ^ 2) ≤ mass p E := by
  let y := Real.exp (L - s * (m + r))
  have hy : 0 ≤ y := (Real.exp_pos _).le
  rw [← hq, ← sum_sub_distrib, mul_sum]
  unfold mass
  refine sum_le_sum fun i _ ↦ ?_
  have hq' : 0 ≤ q i := ht i ▸ mul_nonneg (hp i) (Real.exp_pos _).le
  by_cases h : ((T i - m) / r) ^ 2 < 1
  · have hlo : m - r < T i := by
      by_contra! hh
      have hl : (T i - m) / r ≤ -1 := (div_le_iff₀ hr).2 (by linarith)
      nlinarith [sq_nonneg ((T i - m) / r + 1)]
    have hhi : T i ≤ m + r := by
      by_contra! hh
      have hl : 1 ≤ (T i - m) / r := (le_div_iff₀ hr).2 (by linarith)
      nlinarith [sq_nonneg ((T i - m) / r - 1)]
    rw [ite_eq_left (he i hlo)]
    calc
      _ ≤ y * q i := mul_le_mul_of_nonneg_left (sub_le_self _
          (mul_nonneg hq' (sq_nonneg _))) hy
      _ = p i * Real.exp (s * T i - L + (L - s * (m + r))) := by
        rw [ht i, Real.exp_add]; unfold y; ring
      _ ≤ p i * Real.exp 0 := by
        apply mul_le_mul_of_nonneg_left _ (hp i)
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hhi hs])
      _ = p i := by simp
  · have hl := mul_le_mul_of_nonneg_left (le_of_not_gt h) hq'
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hy (by linarith))
      (by split <;> simp [hp i])

end Occupation
