module

public import PrimedExcess.Lift

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace PrimedExcess


private lemma shiftedD (f : S) (d s : ℕ) :
    coeff d (X^s * D f) = ((d:ℚ) - s) * coeff d (X^s * f) := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split
  next h => rw [coeff_D, Nat.cast_sub h]
  rw [mul_zero]

/-- Shifted powers are converted to neighboring columns by the Euler derivative. See `lem:transfer`. -/
theorem transfer (V J : S) (hd : D V = 3 * (J - V)) (j d s : ℕ) :
    (3*(j:ℚ)+d-s) * atShift (V^j) d s =
      3*(j:ℚ) * atShift (col V J (j-1)) d s := by
  have hp : D (V^j) + 3*((j:S)*V^j) = 3*((j:S)*col V J (j-1)) := by
    rw [D_pow, hd, col]
    cases j <;> simp only [Nat.add_sub_cancel, Nat.cast_zero, pow_succ] <;> ring
  have hi := congrArg (fun f : S => coeff d (X^s * f)) hp
  simp only [mul_add, shiftedD, map_add,
    show ∀ f : S, X^s * (3*((j:S)*f)) = 3*((j:S)*(X^s*f)) from fun f => by ring,
    coeff_ofNat_mul, coeff_natCast_mul] at hi
  unfold atShift
  linear_combination hi

private lemma coeffResidual (V J : S) (j d : ℕ) :
    coeff d (residual V J j) =
    3*(orderParam j d-3)*coeff d (col V J j) -
    4*(orderParam j d-2)*atShift (col V J (j+1)) d 1 -
    9*(j:ℚ)*coeff d (V^(j-1)) +
    36*(j:ℚ)*atShift (col V J (j-1)) d 1 + 12*atShift (V^j) d 1 -
    12*(orderParam j d-2)*atShift (col V J j) d 2 := by
  have h : residual V J j =
      3*D (col V J j) + 9*((j:S)*col V J j) -
      (4*(X^1 * D (col V J (j+1))) +
       4*((3*(j:S)+2)*(X^1 * col V J (j+1)))) -
      9*((j:S)*V^(j-1)) + 36*((j:S)*(X^1*col V J (j-1))) + 12*(X^1*V^j) -
      (12*(X^2*D (col V J j)) + 12*((3*(j:S)+3)*(X^2*col V J j))) := by
    unfold residual
    ring
  rw [h]
  simp only [map_sub, map_add, coeff_ofNat_mul, coeff_natCast_mul,
    add_mul, mul_assoc, shiftedD, coeff_D, atShift, orderParam, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- On the legal parity the differential expression is the normalized residual. See `lem:projection`. -/
theorem projection (V J : S) (hd : D V = 3 * (J - V)) (j d : ℕ)
    (he : Even (j+d)) :
    coeff d (residual V J j) =
      step (orderParam j d) j (coeff d (col V J j)) (atShift (col V J (j+1)) d 1)
        (coeff d (col V J (j-2))) (atShift (col V J (j-1)) d 1)
        (atShift (col V J j) d 2) := by
  have he' := Nat.even_iff.mp he
  have h₄ : orderParam j d - 4 ≠ 0 := by
    intro h
    have hu : (3:ℚ)*j + d = 1 := by unfold orderParam at h; linarith
    have : 3*j + d = 1 := by exact_mod_cast hu
    omega
  have h₆ : orderParam j d - 6 ≠ 0 := by
    intro h
    have hu : (3:ℚ)*j + d = 3 := by unfold orderParam at h; linarith
    have : 3*j + d = 3 := by exact_mod_cast hu
    omega
  have hc : 9*(j:ℚ)*coeff d (V^(j-1)) =
      27*(j:ℚ)*(j-1)/(orderParam j d-6)*coeff d (col V J (j-2)) := by
    by_cases hj : 0 < j
    · have hu := transfer V J hd (j-1) d 0
      rw [Nat.sub_sub, Nat.cast_sub hj] at hu
      simp only [atShift, pow_zero, one_mul, Nat.cast_one, Nat.cast_zero] at hu
      field_simp [h₆]
      unfold orderParam
      linear_combination 9 * hu
    · obtain rfl : j = 0 := by omega
      norm_num
  have ht : 36*(j:ℚ)*atShift (col V J (j-1)) d 1 + 12*atShift (V^j) d 1 =
      36*(j:ℚ)*(orderParam j d-3)/(orderParam j d-4)*atShift (col V J (j-1)) d 1 := by
    have hu := transfer V J hd j d 1
    rw [Nat.cast_one] at hu
    field_simp [h₄]
    unfold orderParam
    linear_combination 12 * hu
  rw [coeffResidual, hc]
  unfold step
  linear_combination ht

/-- Every adapted pair gives a solution on the whole triangle. See `thm:solves`. -/
theorem solves (V J : S) (h : adapted V J) : law (col V J) := by
  refine ⟨?_, fun j d he => ?_⟩
  · simpa only [col, pow_zero, one_mul] using h.2.1
  · rw [← projection V J h.2.2.1 j d he, columns V J h, map_zero]

end PrimedExcess
