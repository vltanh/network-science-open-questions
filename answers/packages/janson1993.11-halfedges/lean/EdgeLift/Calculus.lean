module

public import EdgeLift.Slots

@[expose] public section
open PowerSeries
open scoped Classical
noncomputable section

namespace EdgeLift


private theorem wt (n : ℕ) : weight n ≠ 0 :=
  (Real.Gamma_pos_of_pos (by positivity)).ne'

private theorem wtStep (n : ℕ) : weight (n+2) = (n / 2 + 1 : ℝ) * weight n := by
  unfold weight
  push_cast
  rw [show ((n:ℝ)+2)/2 = n/2+1 by ring, Real.Gamma_add_one (by positivity)]

private theorem empty (v : ℕ) : slots (v+1) 0 = 0 := by
  have he : constantCoeff block = 0 := by
    rw [← coeff_zero_eq_constantCoeff, block, coeff_mk]
    norm_num
  simp [slots, coeff_zero_eq_constantCoeff, map_pow, he]

/-- Iterating the half derivative exposes labelled slots. See `thm:shift`. -/
theorem shifted (v h n : ℕ) :
    (half^[h] (lift v)) n = slots v (n+h) / weight n := by
  induction h generalizing n with
  | zero => simp [lift]
  | succ h ih =>
    rw [Function.iterate_succ_apply', half, ih, show n+1+h = n+h.succ by omega]
    field_simp [wt]

/-- The half derivative gives a triangular fractional equation. See `thm:equation`. -/
theorem equation (v n : ℕ) :
    half (lift (v+1)) n = (v+1 : ℝ) * lift (v+1) n + raiseTerm (lift v) n := by
  rw [show half (lift (v+1)) n = _ from shifted (v+1) 1 n, insertSlot]
  unfold raiseTerm lift
  rcases n with _|_|n
  · norm_num [mul_div_assoc]
  · norm_num [mul_div_assoc]
  · rw [ite_eq_right (by omega), show n+1+1=n+2 by omega, Nat.add_sub_cancel, wtStep]
    push_cast
    field_simp [wt]

/-- Initial data and the triangular equation determine all coefficients. See `thm:unique`. -/
theorem uniqueLift (f : ℕ → ℕ → ℝ) (h0 : f 0 = lift 0)
    (hc : ∀ v, f (v+1) 0 = 0)
    (he : ∀ v n, half (f (v+1)) n = (v+1 : ℝ) * f (v+1) n + raiseTerm (f v) n) :
    f = lift := by
  funext v
  induction v with
  | zero => exact h0
  | succ v ih =>
    funext n
    induction n with
    | zero => simp [hc, lift, empty]
    | succ n hn =>
      have eq := he v n
      rw [ih, hn, ← equation] at eq
      exact mul_left_cancel₀ (div_ne_zero (wt (n+1)) (wt n)) eq

/-- The missing negative half power vanishes on the initial kernel series. See `thm:square`. -/
theorem square (v n : ℕ) :
    lift v 1 = 0 ∧ half (half (lift v)) n = (n / 2 + 1 : ℝ) * lift v (n+2) := by
  constructor
  · cases v with
    | zero => simp [lift, slots, coeff_one]
    | succ v => simp [lift, insertSlot v 0, empty]
  · change (half^[2] (lift v)) n = _
    rw [shifted, lift, wtStep]
    field_simp [wt]

end EdgeLift
