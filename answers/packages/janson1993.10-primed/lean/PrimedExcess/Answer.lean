module

public import PrimedExcess.Newton

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace PrimedExcess


private lemma identity (V J : S) (h : adapted V J) (d : ℕ) :
    (3*(Polynomial.X + 1) + (d : Polynomial ℚ)) *
        (newton V 1 d).comp (Polynomial.X + 1) =
      3*(Polynomial.X + 1) * newton V J d := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono ?_
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_natCast, values V J h.1]
  rw [← Nat.cast_succ, values V 1 h.1]
  have hu := transfer V J h.2.2.1 (n+1) d 0
  simpa only [atShift, pow_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.add_sub_cancel, col, mul_one] using hu

/-- The polynomial vanishes at the prescribed fractional index. See `lem:root`. -/
theorem root (V J : S) (h : adapted V J) (d : ℕ) (hd : 0 < d) :
    (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0 := by
  have hu := congrArg (Polynomial.eval (-(d:ℚ)/3-1)) (identity V J h d)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_natCast] at hu
  rw [show 3*(-(d:ℚ)/3-1+1) = -(d:ℚ) by ring, neg_add_cancel, zero_mul] at hu
  have hz := (mul_eq_zero.mp hu.symm).resolve_left (neg_ne_zero.mpr (show (d:ℚ) ≠ 0 by positivity))
  unfold diagonal
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast]
  rw [show 2*((d:ℚ)/3-1/2)-d = -(d:ℚ)/3-1 by ring]
  exact hz

private lemma affine (d : ℕ) :
    (2 * Polynomial.X - (d:Polynomial ℚ)).natDegree = 1 ∧
    (2 * Polynomial.X - (d:Polynomial ℚ)).leadingCoeff = 2 := by
  have h₂ : (2 * Polynomial.X : Polynomial ℚ).natDegree = 1 := by
    rw [Polynomial.natDegree_mul (by norm_num) Polynomial.X_ne_zero,
      Polynomial.natDegree_ofNat, Polynomial.natDegree_X]
  have h₁ : (d:Polynomial ℚ).natDegree < (2 * Polynomial.X : Polynomial ℚ).natDegree := by
    rw [Polynomial.natDegree_natCast, h₂]
    exact Nat.zero_lt_one
  refine ⟨(Polynomial.natDegree_sub_eq_left_of_natDegree_lt h₁).trans h₂, ?_⟩
  rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree h₁),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, mul_one]
  have hc := Polynomial.leadingCoeff_C (2:ℚ)
  rwa [Polynomial.C_ofNat] at hc

/-- The primed recurrence determines the closed form on the whole triangle. See `thm:formula`. -/
theorem formula (F : ℕ → S) (hf : law F) :
    ∃ V J : S, adapted V J ∧ ∀ d : ℕ,
      (diagonal V J d).natDegree = d ∧
      (diagonal V J d).leadingCoeff = (-2:ℚ)^d / (d.factorial:ℚ) ∧
      (0 < d → (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0) ∧
      ∀ r : ℕ, d ≤ 2*r →
        (diagonal V J d).eval (r:ℚ) = coeff d (F (2*r-d)) := by
  obtain ⟨V,J,h⟩ := construction
  refine ⟨V,J,h,fun d => ?_⟩
  obtain ⟨h₁,h₂⟩ := top V J h d
  obtain ⟨ha,hb⟩ := affine d
  refine ⟨?_,?_,root V J h d, fun r hr => ?_⟩
  · rw [diagonal, Polynomial.natDegree_comp, h₁, ha, mul_one]
  · rw [diagonal, Polynomial.leadingCoeff_comp (ha ▸ one_ne_zero), h₁, h₂, hb]
    rw [div_mul_eq_mul_div, ← mul_pow]
    ring
  · have hh : Even (2*r-d+d) := Nat.even_iff.mpr (by omega)
    rw [diagonal, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_natCast]
    have hu : 2*(r:ℚ)-d = ((2*r-d:ℕ):ℚ) := by rw [Nat.cast_sub hr]; push_cast; rfl
    rw [hu, values V J h.1]
    exact unique _ _ (solves V J h) hf _ _ hh

end PrimedExcess
