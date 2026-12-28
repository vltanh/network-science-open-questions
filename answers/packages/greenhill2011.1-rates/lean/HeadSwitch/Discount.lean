module

public import HeadSwitch.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HeadSwitch

/-- Second moment bound for thinned survivors, `lem:thinning`. -/
theorem thinning (m v : ℕ → ℝ) (q : ℝ) (hq : 1/2 ≤ q) (hu : q ≤ 1)
    (hv : v 0 = 0) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, m (i+1) = q*m i)
    (hb : ∀ i, v (i+1) ≤ q^2*v i + 2*(1-q)*m i) (i : ℕ) :
    v i ≤ 4*m i := by
  induction i with
  | zero => rw [hv]; exact mul_nonneg (by norm_num) (hm 0)
  | succ i ih =>
    apply (hb i).trans
    rw [hs]
    have h := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hu)
      (mul_nonneg (show 0 ≤ 4*q-2 by linarith) (hm i))]

/-- Pathwise discounted lower estimate, `lem:lower`. -/
theorem lower (x z : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, q*x i - (1-q)*b + z i ≤ x (i+1)) (t : ℕ) :
    q^t*x 0 - (1-q^t)*b + noise q z t ≤ x t := by
  induction t with
  | zero => simp [noise]
  | succ t ih =>
    rw [pow_succ, noise]
    linarith only [mul_le_mul_of_nonneg_left ih hq, h t]

/-- Fluctuation energy for discounted innovations, `lem:fluctuation`. -/
theorem fluctuation {I : Type} [Fintype I] (p : I → ℝ) (z : I → ℕ → ℝ)
    (q v : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 ≤ v)
    (ho : ∀ t, ∑ i, p i * noise q (z i) t * z i t = 0)
    (hb : ∀ t, ∑ i, p i * (z i t)^2 ≤ v) (t : ℕ) :
    (1-q) * (∑ i, p i * (noise q (z i) t)^2) ≤ v := by
  induction t with
  | zero => simpa [noise] using hv
  | succ t ih =>
    have expn (i : I) : p i * (noise q (z i) (t+1))^2 =
        q^2 * (p i*(noise q (z i) t)^2) + 2*q * (p i*noise q (z i) t*z i t)
          + p i * (z i t)^2 := by rw [noise]; ring
    simp only [expn, sum_add_distrib, ← mul_sum, ho, mul_zero, add_zero]
    have r := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    have f := mul_le_mul_of_nonneg_left (hb t) (sub_nonneg.mpr hu)
    linarith only [r, f, mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq hu) hv]

end HeadSwitch
