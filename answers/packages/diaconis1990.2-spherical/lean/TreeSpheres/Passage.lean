module

public import TreeSpheres.Quadrature

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeSpheres



lemma stepB (p q x : ℝ) (i : ℕ) :
    B p q x (i+2) = (x*B p q x (i+1) - q*B p q x i) / p := by
  unfold B
  rw [pol]

/-- The auxiliary polynomials are positive and ordered above the spectrum. See `lem:positive`. -/
theorem positiveB (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ B p q x n ∧ B p q x n ≤ B p q x (n+1) := by
  induction n with
  | zero =>
    simp only [B, pol, le_refl, true_and]
    rw [le_div_iff₀ hp]
    linarith
  | succ n ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [stepB, le_div_iff₀ hp]
    have h : 0 ≤ B p q x (n+1) := le_trans (by norm_num) (ih.1.trans ih.2)
    have h₁ := mul_nonneg (sub_nonneg.mpr hx) h
    have h₂ := mul_le_mul_of_nonneg_left ih.2 hq
    linear_combination h₁ + h₂ + B p q x (n+1)*hs

/-- Solution of the one-level passage recurrence. See `thm:passage`. -/
theorem passage (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    pass p q x (i+1) = B p q x i / B p q x (i+1) := by
  induction i with
  | zero =>
    simp only [pass, B, pol, mul_zero, sub_zero, one_div, inv_div]
  | succ i ih =>
    have hn : 0 < B p q x (i+1) := lt_of_lt_of_le zero_lt_one (positiveB p q x hp hq hs hx (i+1)).1
    rw [pass, ih, stepB]
    rw [show x - q*(B p q x i/B p q x (i+1)) =
        (x*B p q x (i+1) - q*B p q x i)/B p q x (i+1) by field_simp]
    rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm p]

/-- Successive stationary-time transforms differ by a conditional passage factor. See `thm:increment`. -/
theorem increment (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    clock p q x (i+2) =
      clock p q x (i+1) * (pass p q x (i+1) / pass p q 1 (i+1)) := by
  have pos (y : ℝ) (hy : 1 ≤ y) (k : ℕ) : 0 < B p q y k :=
    lt_of_lt_of_le zero_lt_one (positiveB p q y hp hq hs hy k).1
  have a := pos x hx i
  have b := pos x hx (i+1)
  have c := pos 1 le_rfl i
  have d := pos 1 le_rfl (i+1)
  rw [passage p q x hp hq hs hx, passage p q 1 hp hq hs le_rfl]
  simp only [clock, Nat.add_sub_cancel, show i+2-1 = i+1 by omega]
  field_simp

/-- The auxiliary recurrence evaluated at one. See `lem:normalization`. -/
theorem normalization (p q a : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (ha : q = p*a) (n : ℕ) :
    (1-a) * B p q 1 n = 1-a^(n+1) := by
  have hh : p + p*a = 1 := by rw [← ha, hs]
  induction n using Nat.twoStepInduction with
  | zero => simp [B, pol]
  | one =>
    simp only [B, pol]
    field_simp
    linear_combination (a-1)*hh
  | more n h k =>
    rw [stepB]
    field_simp
    rw [ha] at *
    linear_combination k - p*a*h + (a^(n+2)-1)*hh

/-- The success probabilities telescope over a block of levels. See `thm:block`. -/
theorem block (p q a : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (ha : q = p*a) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n k : ℕ) :
    (∏ j ∈ range k, pass p q 1 (n+1+j)) = (1-a^(n+1))/(1-a^(n+1+k)) := by
  have h (j : ℕ) : pass p q 1 (j+1) = (1-a^(j+1))/(1-a^(j+2)) := by
    rw [passage p q 1 hp hq hs le_rfl, ← normalization p q a hp.ne' hs ha j,
      ← normalization p q a hp.ne' hs ha (j+1)]
    exact (mul_div_mul_left _ _ (sub_ne_zero.mpr ha₁.ne')).symm
  have g (j : ℕ) : 0 < 1-a^(j+1) :=
    sub_pos.mpr (pow_lt_one₀ ha₀ ha₁ (Nat.succ_ne_zero _))
  induction k with
  | zero =>
    rw [prod_range_zero, Nat.add_zero, div_self (g n).ne']
  | succ k ih =>
    rw [prod_range_succ, ih, show n+1+k = n+k+1 by omega, h (n+k),
      show n+1+(k+1) = n+k+2 by omega]
    exact div_mul_div_cancel₀ (g (n+k)).ne'

end TreeSpheres
