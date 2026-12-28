module

public import ExcessClock.Series

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


lemma mass_sum : HasSum atom (1-q) := by
  simpa [ratios.1] using thresholds.2 0

lemma recenter {T C : ℝ} {H : ℕ → ℝ}
    (n : ℕ) (c : ℝ) (hm : HasSum (fun j => atom j * H j) (T - q * C)) :
    q/2 * scaled n (C - c * late n) + (∑' j, atom j * scaled n (H j) / 2) =
      (T - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ) := by
  have h := ((((hm.mul_left 2).sub (mass_sum.mul_right (n : ℝ))).div_const
    ((n : ℝ)^(2/3 : ℝ))).div_const 2)
  have he := h.congr_fun (g := fun j => atom j * scaled n (H j) / 2) (by
    intro j
    unfold scaled
    ring)
  rw [he.tsum_eq, scaled]
  ring

/-- Passing from dominated capped means to the duration correction. See `thm:transfer`. -/
theorem transfer (T C : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (c : ℝ)
    (hm : ∀ n, HasSum (fun j => atom j * H n j) (T n - q * C n))
    (hc : Tendsto (fun n => scaled n (C n - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto (fun n => scaled n (H n j)) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (H n j)| ≤ A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (T n - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by
  obtain ⟨A, hA⟩ := hb
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun n j => atom j * scaled n (H n j) / 2)
    (g := fun j => atom j * u (j+2) / 2)
    (majorant.mul_left (A/2))
    (fun j => ((hh j).const_mul (atom j)).div_const 2)
    (Eventually.of_forall fun n j => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (thresholds.1 j).1,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mul_le_mul_of_nonneg_left (hA n j) (thresholds.1 j).1])
  have ht := (hc.const_mul (q/2)).add hs
  rw [coefficientSum.2.tsum_eq, mul_zero, zero_add] at ht
  exact ht.congr fun n => recenter n c (hm n)

/-- The expansion on finite weighted path spaces. See `thm:duration`. -/
theorem duration {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (w : ∀ n, Ω n → ℝ)
    (C T : ∀ n, Ω n → ℕ) (R M : ∀ n, Ω n → ℕ → ℕ) (c : ℝ)
    (hr : ∀ n m a j, m < C n a → (m < M n a j ↔ R n a m < j+2))
    (ht : ∀ n m, tail (w n) (T n) m = filtered (w n) (C n) (R n) m)
    (hc : Tendsto (fun n => scaled n (expected (w n) (C n) - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto
      (fun n => scaled n (expected (w n) (capped (C n) (M n) j))) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (expected (w n) (capped (C n) (M n) j))| ≤
      A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (expected (w n) (T n) - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by
  exact transfer _ _ (fun n j => expected (w n) (capped (C n) (M n) j)) c
    (fun n => splitMean (w n) (C n) (T n) (R n) (M n) (hr n) (ht n)) hc hh hb

end ExcessClock
