module

public import StarGap.Stars

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

private theorem power_change (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    y^n - x^n ≤ n * (y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) (hx.trans hxy) hy)
      (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_right (hxy.trans hy)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy n))
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith

/-- Compare the two parameter choices for fixed outside data. See `lem:localBound`. -/
theorem localBound (a b c : ℕ) (r t s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1) :
    joinMass a b c t s - joinMass a b c r 0 ≤
      ((a:ℝ)+b) * (t-r) - if c = 0 then s else 0 := by
  rw [ports _ _ _ _ _ ha hb, ports _ _ _ _ _ ha hb]
  have h₀ : 0 ≤ 1-t := by linarith
  have h₁ : 1-t ≤ 1-r := by linarith
  have h₂ : 1-r ≤ 1 := by linarith
  have hu := power_change _ _ h₀ h₁ h₂ a
  have hv := power_change _ _ h₀ h₁ h₂ b
  have hm := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₀ h₁ a))
    (pow_nonneg (h₀.trans h₁) b)
  have hn := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₀ h₁ b)) (pow_nonneg h₀ a)
  split <;> linarith

/-- Replace one star while averaging over the local exterior. See `lem:comparison`. -/
theorem comparison {I : Type} (A : Finset I) (w : I → ℝ) (a b c : I → ℕ)
    (r t s L D : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ D)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hw' : ∑ i ∈ A, w i ≤ 1)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ i ∈ A, 0 < b i)
    (hD : ∀ i ∈ A, (a i : ℝ)+b i ≤ D)
    (hf : A.Nonempty → ∃ i ∈ A, c i = 0 ∧ L ≤ w i)
    (hl : D * (t-r) ≤ L * s) :
    ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) t s ≤
      ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) r 0 := by
  by_cases h : A.Nonempty
  · obtain ⟨i, hi, hc, hw₀⟩ := hf h
    have hp : L * s ≤ ∑ j ∈ A, w j * (if c j = 0 then s else 0) := by
      apply le_trans _ (single_le_sum (f := fun j => w j * (if c j = 0 then s else 0))
        (fun j hj => mul_nonneg (hw j hj) (by split <;> simp [hs])) hi)
      simpa [hc] using mul_le_mul_of_nonneg_right hw₀ hs
    rw [← sub_nonpos, ← sum_sub_distrib]
    apply le_trans (b := ∑ j ∈ A, (w j * (D * (t-r)) - w j * (if c j = 0 then s else 0)))
    · apply sum_le_sum
      intro j hj
      rw [← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left
        ((localBound _ _ _ _ _ _ (ha j hj) (hb j hj) hr ht ht').trans
          (sub_le_sub (mul_le_mul_of_nonneg_right (hD j hj) (sub_nonneg.mpr ht)) le_rfl))
        (hw j hj)
    · rw [sum_sub_distrib, ← sum_mul]
      have hv := mul_le_mul_of_nonneg_right hw' (mul_nonneg hd (sub_nonneg.mpr ht))
      linarith
  · simp [not_nonempty_iff_eq_empty.mp h]

end StarGap
