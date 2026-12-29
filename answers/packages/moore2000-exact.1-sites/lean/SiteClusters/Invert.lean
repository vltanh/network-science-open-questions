module

public import SiteClusters.Defs

@[expose] public section
open Finset PowerSeries
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace SiteClusters

variable {V : Type}

/-- Substitution at a series with zero constant preserves the constant term. See `lem:zero`. -/
theorem atZero (T F : ℝ⟦X⟧) (hT : constantCoeff T = 0) :
    coeff 0 (F.subst T) = coeff 0 F := by
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero hT
  obtain ⟨G,a,hG⟩ : ∃ G : ℝ⟦X⟧, ∃ a : ℝ, F = X*G+C a :=
    ⟨_,_,eq_X_mul_shift_add_const F⟩
  rw [hG,subst_add ht,subst_mul ht,subst_X ht,subst_C]
  change coeff 0 (T * G.subst T + C a : ℝ⟦X⟧) = _
  simp [coeff_zero_eq_constantCoeff_apply,hT]

/-- Removing the constant term reduces the substitution order by one. See `lem:peel`. -/
theorem peel (T R G : ℝ⟦X⟧) (a : ℝ) (h : T = X * R.subst T) (n : ℕ) :
    coeff (n+1) ((X*G+C a).subst T) = coeff n ((G*R).subst T) := by
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero (by
    change constantCoeff T = 0
    rw [h]
    simp)
  rw [subst_add ht,subst_mul ht,subst_X ht,subst_C,subst_mul ht]
  change coeff (n+1) (T * G.subst T + C a : ℝ⟦X⟧) = _
  rw [map_add,coeff_C,ite_eq_right (Nat.succ_ne_zero n),add_zero]
  have he : T * G.subst T = X * (G.subst T * R.subst T) := by
    calc
      _ = (X * R.subst T) * G.subst T := congrArg (fun t => t * G.subst T) h
      _ = _ := by ring
  rw [he,coeff_succ_X_mul]

/-- The coefficient identity for the induction follows by differentiating a product. See `lem:step`. -/
theorem step (G R : ℝ⟦X⟧) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) ((G + X * derivative G) * R^(n+2)) =
      ((n : ℝ)+2) * coeff n (derivative (G*R) * R^(n+1)) := by
  have he : derivative (G * R^(n+2)) + C ((n:ℝ)+1) * (derivative G * R^(n+2)) =
      C ((n:ℝ)+2) * (derivative (G*R) * R^(n+1)) := by
    rw [Derivation.leibniz,Derivation.leibniz,derivative_pow]
    rw [show n+2-1=n+1 by omega]
    simp only [smul_eq_mul,map_natCast,Nat.cast_add,Nat.cast_ofNat,
      map_add,map_one,map_ofNat,pow_succ]
    ring
  have hc := congrArg (coeff n) he
  rw [map_add,coeff_derivative,coeff_C_mul,coeff_C_mul] at hc
  rw [add_mul G,mul_assoc X,map_add,coeff_succ_X_mul]
  linear_combination hc

/-- Lagrange inversion for a formal power series evaluated at an implicit argument. See `thm:lagrange`. -/
theorem lagrange (T R F : ℝ⟦X⟧) (h : T = X * R.subst T) (n : ℕ) :
    ((n : ℝ)+1) * coeff (n+1) (F.subst T) = coeff n (derivative F * R^(n+1)) := by
  have ht : constantCoeff T = 0 := by rw [h]; simp
  induction n generalizing F with
  | zero =>
    obtain ⟨G,a,hG⟩ : ∃ G : ℝ⟦X⟧, ∃ a : ℝ, F = X*G+C a :=
      ⟨_,_,eq_X_mul_shift_add_const F⟩
    rw [hG,peel T R G a h,atZero T _ ht]
    simp [Derivation.leibniz,coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    obtain ⟨G,a,hG⟩ : ∃ G : ℝ⟦X⟧, ∃ a : ℝ, F = X*G+C a :=
      ⟨_,_,eq_X_mul_shift_add_const F⟩
    have hd : derivative (X*G+C a) = G + X*derivative G := by
      simp [Derivation.leibniz,add_comm]
    rw [hG,hd,peel T R G a h]
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 from by positivity)
    rw [mul_left_comm,ih (G*R),step]
    push_cast
    ring

end SiteClusters
