module

public import MarkedSkeleton.Marking

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace MarkedSkeleton


open PowerSeries

lemma finite_terms (f : Series) (m : ℕ) :
    X^(m+1) ∣ subst (X * packet) f -
      ∑ j ∈ range (m+1), C (coeff j f) * (X * packet)^j := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero, map_sum, coeff_subst' packet_subst]
  simp_rw [coeff_C_mul, smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro j hj
  rw [mem_support] at hj
  simp only [Finset.mem_coe, mem_range]
  by_contra! h
  have hz : coeff i ((X * packet)^j) = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (dvd_mul_right X packet) j) i (by omega)
  exact hj (mul_eq_zero_of_right _ hz)

lemma decorated_coeff (f g : Series) (m : ℕ) :
    coeff m (subst (X * packet) f * g) =
      ∑ j ∈ range (m+1), coeff j f * coeff (m - j) (packet^j * g) := by
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (finite_terms f m) g) m (by omega)
  rw [sub_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_assoc, coeff_C_mul, mul_pow, mul_assoc, coeff_X_pow_mul']
  simp [hj']

lemma active_low {n e j : ℕ} (hj : j < e) : coeff j (active n e) = 0 := by
  have h : X ∣ exp ℚ - 1 := X_dvd_iff.mpr (by simp)
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h e) _) _ hj

/-- The marking formula on each fixed connected support. See `thm:regroup`. -/
theorem regroup {n e : ℕ} (hn : 0 < n) (he : n ≤ e+1) (r : ℕ) :
    (if n+r = e then (1 : ℚ) else 0) =
      ∑ k ∈ range (r+2), PowerSeries.coeff (n+k-1) (active n e) *
        ∑ q ∈ range (r + 1 - k + 1), (n.choose q : ℚ) * mass r k q := by
  rw [← coeff_X_pow (n+r) e, ← support n e, decorated_coeff,
    show n+r+1 = (n-1)+(r+2) from by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range (n-1)), zero_add]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n-1+k = n+k-1 from by omega, show n+r-(n+k-1) = r+1-k from by omega,
      marking hn]
  · intro i hi
    rw [mem_range] at hi
    rw [active_low (by omega), zero_mul]

end MarkedSkeleton
