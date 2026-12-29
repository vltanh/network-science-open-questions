module

public import RankTilt.Marginal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem sum_quot {J : Type} (T : Finset J) (f : J → ℝ) (c : ℝ) :
    (∑ j ∈ T, f j) / c = ∑ j ∈ T, f j / c := by simp only [div_eq_mul_inv,sum_mul]

private theorem exp_weighted {J : Type} (T : Finset J) (w y : J → ℝ)
    (u x z : ℝ) (hu : 0 ≤ u) (hw : ∀ j ∈ T, 0 ≤ w j)
    (hs : u + ∑ j ∈ T, w j = 1)
    (hz : z ≤ u*x + ∑ j ∈ T, w j * y j) :
    Real.exp z ≤ u * Real.exp x + ∑ j ∈ T, w j * Real.exp (y j) := by
  have h (x : ℝ) : x-z+1 ≤ Real.exp x / Real.exp z :=
    (Real.add_one_le_exp _).trans_eq (Real.exp_sub _ _)
  have he := add_le_add (mul_le_mul_of_nonneg_left (h x) hu)
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h (y j)) (hw j hj))
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,←sum_mul,
    ←mul_div_assoc,←sum_quot,←add_div] at he
  have h₁ : 1 ≤ (u * Real.exp x + ∑ j ∈ T, w j * Real.exp (y j)) / Real.exp z := by
    apply le_trans _ he
    linarith [congrArg (fun a => a*z) hs]
  simpa using (le_div_iff₀ (Real.exp_pos _)).mp h₁

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem restricted_log (F : Ω → ℝ) (W : Ω → Prop) (C δ : ℝ)
    (hδ : δ < 1) (hW : 1 - δ ≤ mean F 1 (fun x => if W x then 1 else 0))
    (h : mean F 0 (fun x => if W x then Real.exp (F x-C) else 0) ≤ 1) :
    Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) ≤ C - Real.log (1-δ) := by
  have hp : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf : 0 < ∑ x, Real.exp (F x) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have he : mean F 0 (fun x => if W x then Real.exp (F x-C) else 0) =
      mean F 1 (fun x => if W x then 1 else 0) *
        ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) / Real.exp C := by
    rw [mean_zero,mean,sum_mul,sum_quot,sum_quot]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [tilted,partition,one_mul]
    split
    · rw [Real.exp_sub]
      field_simp
    simp
  rw [he,div_le_iff₀ (Real.exp_pos _),one_mul] at h
  rw [le_sub_iff_add_le,←Real.log_mul (by positivity) (sub_pos.mpr hδ).ne']
  apply (Real.log_le_iff_le_exp (by have := sub_pos.mpr hδ; positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans h

/-- Transfer a weighted exponential bound from a high probability event under the tilted law. -/
theorem weightedTransfer {Ω J : Type} [Fintype Ω] [Nonempty Ω]
    (F D : Ω → ℝ) (T : Finset J) (R : J → Ω → ℝ) (W : Ω → Prop)
    (u : ℝ) (w : J → ℝ) (A B L δ : ℝ) (hu : 0 ≤ u) (hw : ∀ j ∈ T, 0 ≤ w j)
    (hs : u + ∑ j ∈ T, w j = 1) (hδ : δ < 1)
    (hW : 1 - δ ≤ mean F 1 (fun x => if W x then 1 else 0))
    (hD : mean F 0 (fun x => Real.exp (D x)) ≤ Real.exp A)
    (hR : ∀ j ∈ T, mean F 0 (fun x => if W x then Real.exp (R j x) else 0) ≤ Real.exp B)
    (hF : ∀ x, W x → F x ≤ L + u*D x + ∑ j ∈ T, w j * R j x) :
    Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) ≤
      L + u*A + (1-u)*B - Real.log (1-δ) := by
  let C := L + u*A + (1-u)*B
  let Y (j : J) (x : Ω) := if W x then Real.exp (R j x) / Real.exp B else 0
  have hY (j : J) (hj : j ∈ T) : mean F 0 (Y j) ≤ 1 := by
    have he (x : Ω) : Y j x = (if W x then Real.exp (R j x) else 0) / Real.exp B := by
      unfold Y
      split <;> simp
    simp only [funext he,mean_div]
    exact (div_le_one (Real.exp_pos _)).mpr (hR j hj)
  have hX : mean F 0 (fun x => Real.exp (D x - A)) ≤ 1 := by
    simp only [Real.exp_sub,mean_div]
    exact (div_le_one (Real.exp_pos _)).mpr hD
  refine restricted_log F W C δ hδ hW ?_
  have hx (x : Ω) : (if W x then Real.exp (F x-C) else 0) ≤
      u * Real.exp (D x - A) + ∑ j ∈ T, w j * Y j x := by
    by_cases h : W x
    · simp only [Y,h,ite_true,←Real.exp_sub]
      apply exp_weighted _ _ _ _ _ _ hu hw hs
      simp only [mul_sub,sum_sub_distrib,←sum_mul]
      unfold C
      linarith [hF x h,congrArg (fun a => a*B) hs]
    simp only [Y,h,ite_false,mul_zero,sum_const_zero,add_zero]
    positivity
  refine (mean_mono F 0 hx).trans ?_
  simp only [mean_add,mean_sum,mean_scale]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hX hu)
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hY j hj) (hw j hj))
  simpa only [mul_one,hs] using hh

end RankTilt
