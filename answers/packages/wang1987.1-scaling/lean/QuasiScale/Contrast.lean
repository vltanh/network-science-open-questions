module

public import QuasiScale.Speed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuasiScale


/-- Linear invariant of the dyad contrasts. See `lem:residue`. -/
theorem residue (c a : ℝ) :
    let C := c - (7/32)*a
    let A := (11/16)*a
    C - (7/10)*A = c - (7/10)*a := by
  dsimp
  ring

/-- A contracting transverse coordinate controls drift along the fixed line. See `lem:drift`. -/
theorem drift (s z : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hz : ∀ k, 0 ≤ z k)
    (hc : ∀ k, z (k+1) ≤ 9/10 * z k)
    (hs : ∀ k, |s (k+1) - s k| ≤ K*z k) (k : ℕ) :
    |s k - s 0| ≤ 10*K*(z 0 - z k) := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h := abs_sub_le (s (j+1)) (s j) (s 0)
    have h₁ := mul_le_mul_of_nonneg_left (hc j) hK
    have h₂ := mul_nonneg hK (hz j)
    linarith [hs j]

end QuasiScale
