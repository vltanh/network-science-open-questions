module

public import PrimedExcess.Unit

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace PrimedExcess


lemma D_mul (f g : S) : D (f*g) = D f*g + f*D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

lemma D_pow (f : S) (n : ℕ) : D (f^n) = (n:S) * f^(n-1) * D f := by
  simp only [D, derivative_pow]
  ring

private lemma D_nat (n : ℕ) : D (n:S) = 0 := by simp [D]

private lemma D_three : D 3 = 0 := by simpa using D_nat 3
private lemma D_four : D 4 = 0 := by simpa using D_nat 4
private lemma D_twelve : D 12 = 0 := by simpa using D_nat 12

private lemma D_K (V J : S) (hd : D V = 3 * (J - V)) :
    D (K V) = -24*X^2 - 12*X*J + 8*X*V := by
  have h₁ (f g : S) : D (f-g) = D f - D g := by simp [D, mul_sub]
  have hx : D X = X := by simp [D]
  simp only [K, h₁, D_three, D_four, D_twelve, D_mul, D_pow, hd, hx]
  norm_num
  ring

/-- The differentiated quadratic controls the constant term of the column residual. See `lem:compatibility`. -/
theorem compatibility (V J : S) (hd : D V = 3 * (J - V)) :
    2*(K V*J + 6*X)*B V J = K V * D (A V J) - 12*X*(J+4*X)*A V J := by
  have h₁ (f g : S) : D (f-g) = D f - D g := by simp [D, mul_sub]
  have h₂ (f g : S) : D (f+g) = D f + D g := by simp [D, mul_add]
  have hx : D X = X := by simp [D]
  simp only [A, h₁, h₂, D_three, D_twelve, D_mul, D_pow, D_K V J hd, hx]
  norm_num
  unfold B K
  ring

private lemma second (V J : S) (h : adapted V J) : B V J = 0 := by
  obtain ⟨hv,hj,hd,ha⟩ := h
  have hs := compatibility V J hd
  rw [ha, show D 0 = 0 by simp [D], mul_zero, mul_zero, sub_zero] at hs
  have hn : 2 * (K V * J + 6 * X) ≠ 0 := by
    intro hz
    apply_fun constantCoeff at hz
    rw [coeff_zero_eq_constantCoeff_apply] at hj
    norm_num [K, hj, map_ofNat] at hz
  exact (mul_eq_zero.mp hs).resolve_left hn

/-- Powers of a common unit annihilate the differential residual. See `thm:columns`. -/
theorem columns (V J : S) (h : adapted V J) (j : ℕ) :
    residual V J j = 0 := by
  have hb := second V J h
  obtain ⟨_,_,hd,ha⟩ := h
  cases j with
  | zero =>
    rw [← hb]
    norm_num [residual, col, D_mul, hd, B, K]
    ring
  | succ j =>
    have hi : residual V J (j+1) = V^j * (V*B V J + 3*((j:S)+1)*A V J) := by
      simp only [residual, col, D_mul, D_pow, hd, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, A, B, K]
      simp only [pow_succ]
      ring
    rw [hi, hb, ha]
    ring

end PrimedExcess
