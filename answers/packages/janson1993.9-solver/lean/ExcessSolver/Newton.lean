module

public import ExcessSolver.Existence
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


private lemma decompose (f : S) (h : coeff 0 f = 1) :
    ∃ W : S, f-1 = X*W := by
  rw [coeff_zero_eq_constantCoeff_apply] at h
  exact X_dvd_iff.mpr (by simp [h])

/-- The Newton polynomial reproduces all natural column values. See `lem:values`. -/
theorem values (f g : S) (hf : coeff 0 f = 1) (n d : ℕ) :
    (newton f g d).eval (n:ℚ) = coeff d (f^n*g) := by
  let a (k : ℕ) := coeff d ((f-1)^k*g) * (n.choose k:ℚ)
  have h₁ : (newton f g d).eval (n:ℚ) = ∑ k ∈ range (d+1), a k := by
    rw [newton, Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    unfold a
    rw [Nat.cast_choose_eq_descPochhammer_div]
    ring
  have h₂ : coeff d (f^n * g) = ∑ k ∈ range (n+1), a k := by
    have he : f^n = ∑ k ∈ range (n+1), (f-1)^k*(n.choose k:S) := by
      simpa using add_pow (f-1) 1 n
    rw [he, sum_mul, map_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_right_comm, coeff_mul_natCast]
  rw [h₁, h₂]
  rcases le_total d n with hd | hj
  · apply sum_subset (range_mono (Nat.add_le_add_right hd _))
    intro k _ hk
    rw [mem_range, not_lt] at hk
    obtain ⟨W,hw⟩ := decompose f hf
    unfold a
    rw [hw, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega), zero_mul]
  · symm
    apply sum_subset (range_mono (Nat.add_le_add_right hj _))
    intro k _ hk
    rw [mem_range, not_lt] at hk
    unfold a
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The column polynomial has exact degree and leading coefficient. See `thm:top`. -/
theorem top (f g : S) (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (hl : coeff 1 f ≠ 0) (d : ℕ) :
    (newton f g d).natDegree = d ∧
    (newton f g d).leadingCoeff = (coeff 1 f)^d/(d.factorial:ℚ) := by
  obtain ⟨W,hw⟩ := decompose f hf
  have h₁ := congrArg (coeff 1) hw
  rw [map_sub, coeff_one, coeff_succ_X_mul 0] at h₁
  have hw₀ : constantCoeff W = coeff 1 f := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa using h₁.symm
  have hi : coeff d ((f-1)^d * g) = (coeff 1 f)^d := by
    rw [hw, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hw₀,
      ← coeff_zero_eq_constantCoeff_apply, hg, mul_one]
  have htop : (newton f g d).coeff d = (coeff 1 f)^d/(d.factorial:ℚ) := by
    rw [newton, Polynomial.finsetSum_coeff, sum_eq_single d]
    · have hu : (descPochhammer ℚ d).coeff d = 1 := by
        simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ d).coeff_natDegree
      rw [Polynomial.coeff_C_mul, hi, hu, mul_one]
    · intro k hk hkd
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]
      rw [mem_range] at hk
      omega
    · simp
  have hle : (newton f g d).natDegree ≤ d := by
    unfold newton
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    rw [mem_range] at hk
    omega
  have he : (newton f g d).natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle ?_
    rw [htop]
    exact div_ne_zero (pow_ne_zero _ hl) (by positivity)
  refine ⟨he, ?_⟩
  rw [← Polynomial.coeff_natDegree, he, htop]

end ExcessSolver
