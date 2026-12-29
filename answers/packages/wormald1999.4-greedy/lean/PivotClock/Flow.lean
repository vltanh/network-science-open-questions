module

public import PivotClock.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PivotClock

open Real MeasureTheory

/-- The moving argument cancels the linear transport term. See `lem:transport`. -/
theorem transport (n : ℕ) (x : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (h w : ℝ → ℝ)
    (t y q r a : ℝ) (hw : w t ≠ 0) (hx : ∀ k < n, HasDerivAt (x k) (v k) t)
    (hh : HasDerivAt h (q / w t) t) (hd : HasDerivAt w (-(1+r)*q / w t) t)
    (hp : let z := moving h w y t
      series n v z = -a + q / (w t)^2 * (r - (1+r)*z) * slope n (fun k => x k t) z) :
    HasDerivAt (fun s => series n (fun k => x k s) (moving h w y s)) (-a) t := by
  let z := moving h w y
  let c := q / w t ^ 2 * (r - (1+r)*z t)
  have hz : HasDerivAt z (-c) t := by
    apply (((hh.sub_const y).fun_div hd hw).const_add 1).congr_deriv
    dsimp [c,z,moving]
    field_simp
    ring
  have hterm (k : ℕ) (hk : k ∈ range n) :
      HasDerivAt (fun s => x k s * z s ^ k)
        (v k * z t ^ k + (x k t * k * z t ^ (k-1)) * (-c)) t := by
    apply ((hx k (mem_range.mp hk)).fun_mul (hz.fun_pow k)).congr_deriv
    ring
  apply (HasDerivAt.fun_sum hterm).congr_deriv
  rw [sum_add_distrib, ← sum_mul]
  change series n v (z t) + slope n (fun k => x k t) (z t) * (-c) = -a
  change series n v (z t) = -a + c * slope n (fun k => x k t) (z t) at hp
  rw [hp]
  ring

lemma boundPow {z : ℝ} (hp : 0 < z) (k : ℕ) :
    exp (k * (1-z⁻¹)) ≤ z^k := by
  calc
    _ ≤ exp (k * log z) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) (by positivity))
    _ = _ := by rw [exp_natCast_mul,exp_log hp]

/-- The derivative of the initial polynomial has a uniform lower estimate. See `lem:initial`. -/
theorem initial (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 ≤ h) (hu : h ≤ d / 2) :
    base d h - 4 ≤ (d : ℝ) * (1 - h / d)^(d-1) := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have hpos : 0 < 1 - h / d := by
    rw [sub_pos, div_lt_iff₀ pd]
    linarith
  have hl : -h - 2*h^2/d ≤ d * (1-(1-h/d)⁻¹) := by
    have hd' : 0 < (d:ℝ)-h := by linarith
    field_simp [hd']
    nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ (d:ℝ)-2*h by linarith)]
  have e : h^2 / 2 ≤ exp h := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp h hh 2
  have e' : exp (-h) * h^2 ≤ 2 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos h)]
    linarith
  have hle : 1 - h/d ≤ 1 := sub_le_self _ (by positivity)
  calc
    base d h - 4 ≤ (d : ℝ) * (exp (-h) * (- (2*h^2/d) + 1)) := by
      unfold base
      field_simp
      nlinarith
    _ ≤ d * exp (-h - 2*h^2/d) := by
      rw [sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le) pd.le
    _ ≤ d * (1 - h/d)^d :=
      mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hl).trans (boundPow hpos d)) pd.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpos.le hle (by omega)) pd.le

end PivotClock
