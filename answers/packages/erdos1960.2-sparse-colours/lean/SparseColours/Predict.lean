module

public import SparseColours.Motifs

/-! A sign prediction estimate for truncations of orthogonal expansions. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
variable (w : A → ℝ) (z : I → A → ℝ) (b : I → ℝ)

omit [Fintype I] in
theorem ortho_sum (s : Finset I)
    (ho : ∀ i j, ∑ x, w x * z i x * z j x = if i = j then 1 else 0) :
    ∑ x, w x * (∑ i ∈ s, b i * z i x)^2 = ∑ i ∈ s, (b i)^2 := by
  have hx (i j : I) :
      ∑ x, w x * z i x * (b j * z j x) = b j * (if i = j then 1 else 0) := by
    rw [← ho, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h (i : I) (hi : i ∈ s) :
      ∑ x, w x * z i x * (∑ j ∈ s, b j * z j x) = b i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hx, mul_ite, hi]
  calc
    _ = ∑ x, ∑ i ∈ s, b i * (w x * z i x * (∑ j ∈ s, b j * z j x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, h i hi, pow_two]

omit [Fintype A] [Fintype I] [DecidableEq I] in
theorem sign_point (y p η : ℝ) :
    η^2 * ((if y*p ≤ 0 then (1:ℝ) else 0) - (if y^2 ≤ η^2 then 1 else 0)) ≤
      (y-p)^2 := by
  split_ifs <;> nlinarith [sq_nonneg p, sq_nonneg (y-p), sq_nonneg η]

theorem sign_bound (Y P : A → ℝ) (degree : I → ℕ) (D : ℕ) (η : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (ho : ∀ i j, ∑ x, w x * z i x * z j x = if i = j then 1 else 0)
    (hp : ∀ x, Y x - P x = ∑ i ∈ Finset.univ.filter (fun i => D < degree i), b i * z i x) :
    (D : ℝ) * η^2 *
      (∑ x, w x * ((if Y x * P x ≤ 0 then (1:ℝ) else 0) -
                    (if Y x ^ 2 ≤ η^2 then 1 else 0))) ≤
      ∑ i, (degree i : ℝ) * (b i)^2 := by
  let s := Finset.univ.filter (fun i => D < degree i)
  calc
    _ ≤ (D : ℝ) * ∑ x, w x * (Y x - P x)^2 := by
      rw [mul_assoc, Finset.mul_sum (a := η^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro x _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sign_point (Y x) (P x) η) (hw x)
    _ = (D : ℝ) * ∑ i ∈ s, (b i)^2 := by
      simp_rw [hp]
      rw [ortho_sum w z b s ho]
    _ ≤ ∑ i ∈ s, (degree i : ℝ) * (b i)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hle := le_of_lt (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (by intros; positivity)

end

end SparseColours
