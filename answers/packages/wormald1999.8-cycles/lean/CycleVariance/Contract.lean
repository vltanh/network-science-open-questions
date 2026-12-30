module

public import CycleVariance.Spectrum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleVariance



/-- The fixed composition transition has constant eigenvalue on the complement. See `lem:fixed`. -/
theorem fixedChannel {I : Type} [Fintype I] (s z : I → ℝ) (r : ℝ)
    (h : ∑ i, s i * z i = 0) (i : I) :
    ∑ j, (((r+1)*s i*s j - if i = j then 1 else 0)/r) * z j = -z i/r := by
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp only [sub_mul]
  rw [sum_sub_distrib]
  simp only [mul_assoc, ← Finset.mul_sum,h]
  simp [ite_mul]

/-- The Hamilton cycle shifts sum to the logarithm of the second moment factor. See `lem:ham`. -/
theorem hamilton (r : ℝ) (hr : 1 < r) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) *
      (((-1 : ℝ)^(k+1)-1)/r^(k+1))^2) (Real.log ((r+1)/(r-1))) := by
  have hr₀ : 0 < r := by linarith
  have h : |1/r| < 1 := by rw [abs_of_pos (by positivity), div_lt_iff₀ hr₀]; linarith
  have h' : |(-1)/r| < 1 := by simpa only [neg_div,abs_neg] using h
  have hu : 0 < 1-1/r := by linarith [le_abs_self (1/r)]
  have hv : 0 < 1-(-1)/r := by linarith [le_abs_self ((-1)/r)]
  have he : Real.log ((r+1)/(r-1)) =
      -Real.log (1-1/r) - -Real.log (1-(-1)/r) := by
    rw [show (r+1)/(r-1) = (1-(-1)/r)/(1-1/r) by field_simp; ring,
      Real.log_div hv.ne' hu.ne']
    ring
  rw [he]
  apply ((Real.hasSum_pow_div_log_of_abs_lt_one h).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one h')).congr_fun
  intro k
  have he' : ((-1 : ℝ)^(k+1))^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  simp only [div_pow,one_pow]
  have hpow : 0 < r^(k+1) := by positivity
  field_simp
  linarith

/-- Successive common cycle factors admit a single geometric upper bound. See `lem:shared`. -/
theorem shared (b p t : ℝ) (hp : 2*b < p-1) (ht : 0 ≤ t) (hb : t ≤ b) :
    0 ≤ 2*(b-t)/(p-1-2*t) ∧ 2*(b-t)/(p-1-2*t) ≤ 2*b/(p-1) := by
  have h₁ : 0 < p-1-2*t := by linarith
  have h₂ : 0 < p-1 := by linarith
  refine ⟨div_nonneg (by linarith) h₁.le,?_⟩
  rw [div_le_div_iff₀ h₁ h₂]
  nlinarith

end CycleVariance
