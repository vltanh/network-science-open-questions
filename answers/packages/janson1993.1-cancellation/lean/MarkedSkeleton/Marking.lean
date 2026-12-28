module

public import MarkedSkeleton.Signs

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace MarkedSkeleton


open PowerSeries

lemma packet_inv : packet⁻¹ * packet = 1 := by
  rw [mul_comm, PowerSeries.mul_inv_cancel packet (by simp)]

lemma mass_vanish {r k q : ℕ} (h : r + 1 - k < q) : mass r k q = 0 := by
  have hdiv : X ∣ packet * ghosts - 1 := X_dvd_iff.mpr (by simp)
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv q)
    (packet⁻¹ * packet^k)) _ h

/-- Nonempty decorations mark their assigned vertices. See `lem:marking`. -/
theorem marking {n : ℕ} (hn : 0 < n) (k r : ℕ) :
    PowerSeries.coeff (r + 1 - k) (packet^(n + k - 1) * ghosts^n) =
      ∑ q ∈ range (r + 1 - k + 1), (n.choose q : ℚ) * mass r k q := by
  have h : packet^(n+k-1) * ghosts^n =
      packet⁻¹ * packet^k * (packet * ghosts - 1 + 1)^n := by
    rw [sub_add_cancel, mul_pow, ← mul_assoc, mul_assoc packet⁻¹, ← pow_add,
      show k+n = (n+k-1)+1 from by omega, pow_succ', ← mul_assoc, packet_inv, one_mul]
  rw [h, add_pow, Finset.mul_sum, map_sum]
  apply Finset.sum_congr_of_eq_on_inter
  · intro q _ hq
    simp only [mem_range, not_lt] at hq
    rw [one_pow, mul_one, ← mul_assoc, coeff_mul_natCast]
    exact mul_eq_zero_of_left (mass_vanish (by omega)) _
  · intro q _ hq
    simp only [mem_range, not_lt] at hq
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · intro q _ _
    rw [one_pow, mul_one, ← mul_assoc, coeff_mul_natCast, mul_comm]
    rfl

/-- The unmarked unicycle weight vanishes in positive excess. See `lem:cycle`. -/
theorem noUnmarkedCycle {r : ℕ} (hr : 0 < r) : mass r 1 0 = 0 := by
  simp [mass, coeff_one, hr.ne']

end MarkedSkeleton
