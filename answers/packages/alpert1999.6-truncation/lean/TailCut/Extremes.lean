module

public import TailCut.Bounds

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


/-- The worst paired excess in an interval is its positive spectral mass. See `lem:support`. -/
theorem support {I : Type} [Fintype I] (z : I → ℝ) (a b : ℝ) (hab : a ≤ b) :
    IsGreatest {y : ℝ | ∃ u : I → ℝ, (∀ i, a ≤ u i ∧ u i ≤ b) ∧
      y = ∑ i, (u i-a)*z i} ((b-a)*∑ i, max (z i) 0) := by
  constructor
  · refine ⟨fun i => if 0 ≤ z i then b else a, ?_, ?_⟩
    · intro i
      by_cases h : 0 ≤ z i <;> simp [h,hab]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ z i
    · simp [h]
    simp [h,max_eq_right (not_le.mp h).le]
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (le_max_left (z i) 0)
      (sub_nonneg.mpr (hu i).1) |>.trans (mul_le_mul_of_nonneg_right (sub_le_sub (hu i).2 (le_refl a)) (le_max_right _ _))

/-- Attaining the full leaf score forces all mass into the first direction. See `lem:leaves`. -/
theorem leafEquality {I : Type} [Fintype I] (x : ℝ) (y w : I → ℝ) (m h : ℝ)
    (_hx : 0 ≤ x) (hy : ∀ i, 0 ≤ y i) (hh : 0 < h) (hw : ∀ i, w i < h)
    (budget : x + ∑ i, y i ≤ m)
    (best : h*m ≤ h*x + ∑ i, w i*y i) : x = m := by
  have bound : (∑ i, w i*y i) ≤ ∑ i, h*y i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).le (hy i)
  have eq : (∑ i, w i*y i) = ∑ i, h*y i := by
    rw [← Finset.mul_sum] at bound ⊢
    linarith only [bound,best,mul_le_mul_of_nonneg_left budget hh.le]
  have zero : ∀ i, y i = 0 := by
    intro j
    by_contra hn
    have lt : (∑ i, w i*y i) < ∑ i, h*y i :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i).le (hy i))
        ⟨j,mem_univ _, mul_lt_mul_of_pos_right (hw j) (lt_of_le_of_ne (hy j) (Ne.symm hn))⟩
    exact lt.ne eq
  simp only [zero, mul_zero, sum_const_zero, add_zero] at best budget
  exact le_antisymm budget (le_of_mul_le_mul_left best hh)

end TailCut
