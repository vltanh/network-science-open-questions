module

public import HalfLoop.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

open Polynomial

/-- Multiplication by the reference polynomial preserves its initial range of coefficients. See `lem:low`. -/
theorem lowMul (P R : Polynomial ℤ) (b : ℕ) (hp : low P b) (k : ℕ) (hk : k ≤ b) :
    (P*R).coeff k = R.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (0,k)]
  · simp [hp.1]
  · rintro ⟨i,j⟩ h hne
    have hij : i + j = k := Finset.mem_antidiagonal.mp h
    have hi : 0 < i := by
      by_contra! hn
      exact hne (by simp [show i=0 by omega, show j=k by omega])
    simp [hp.2 i hi (by omega)]
  · simp

/-- The degree bound and sign of the initial coefficients force equality. See `thm:rigidity`. -/
theorem rigidity (P Q : Polynomial ℤ) (L : ℕ) (hL : 1 ≤ L)
    (hp : low P (L+1)) (hq : negative Q) (hp' : P.leadingCoeff = -2)
    (hq' : Q.leadingCoeff = -2) (hd : Q.natDegree ≤ P.natDegree + L)
    (hdiv : P ∣ (1 + Polynomial.X) * Q) : Q = P := by
  obtain ⟨R,hR⟩ := hdiv
  have hX : 1 + X ≠ (0 : Polynomial ℤ) := by
    simpa [add_comm] using X_add_C_ne_zero (1 : ℤ)
  have dX : (1 + X : Polynomial ℤ).natDegree = 1 := by
    simp
  have lX : (1 + X : Polynomial ℤ).leadingCoeff = 1 := by
    simpa [add_comm] using leadingCoeff_X_add_C (1 : ℤ)
  have p0 : P ≠ 0 := by intro hn; simp [hn] at hp'
  have q0 : Q ≠ 0 := by intro hn; simp [hn] at hq'
  have r0 : R ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at hR
    exact mul_ne_zero hX q0 hR
  have dr := congrArg natDegree hR
  rw [natDegree_mul hX q0, natDegree_mul p0 r0, dX] at dr
  have hbound : R.natDegree ≤ L+1 := by omega
  have hr := congrArg leadingCoeff hR
  rw [leadingCoeff_mul, leadingCoeff_mul, lX, hp', hq'] at hr
  have hlead : R.coeff R.natDegree = 1 := by
    change R.leadingCoeff = 1
    omega
  have hcoeff (k : ℕ) (hk : k ≤ L) :
      R.coeff (k+1) = Q.coeff (k+1) + Q.coeff k := by
    rw [← lowMul P R (L+1) hp _ (by omega), ← hR, add_mul, one_mul, coeff_add, coeff_X_mul]
  have h0 : R.coeff 0 = 1 := by
    rw [← lowMul P R (L+1) hp _ (by omega), ← hR, add_mul, one_mul, coeff_add,
        coeff_X_mul_zero, hq.1, add_zero]
  have hdeg : R.natDegree = 1 := by
    rcases Nat.eq_zero_or_pos R.natDegree with h|h
    · have h₁ := hcoeff 0 (by omega)
      have h₂ := hcoeff 1 hL
      rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 0+1), hq.1] at h₁
      rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 1+1)] at h₂
      have hn := hq.2 (1+1) (by omega)
      linarith only [hn,h₁,h₂]
    by_contra hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hk] at hlead
    have hh := hcoeff k (by omega)
    have hn₁ := hq.2 k (by omega)
    have hn₂ := hq.2 (k+1) (by omega)
    linarith only [hlead,hh,hn₁,hn₂]
  have he : R = 1 + X := by
    ext k
    rcases k with _|_|k
    · simp [h0]
    · rw [hdeg] at hlead
      simpa [coeff_one] using hlead
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k+2),
        coeff_eq_zero_of_natDegree_lt (by omega : (1 + X : Polynomial ℤ).natDegree < k+2)]
  rw [he, mul_comm P] at hR
  exact mul_left_cancel₀ hX hR

end HalfLoop
