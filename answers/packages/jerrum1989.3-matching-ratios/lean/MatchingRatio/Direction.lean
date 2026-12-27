module

public import MatchingRatio.Comparison
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable def value (a : I → ℤ) (x : I → ℝ) := ∑ i, (a i : ℝ) * x i

omit [DecidableEq I] in
theorem shift (a d : I → ℤ) (x : I → ℝ) (t : ℝ) :
    value a (fun i => x i + t * d i) = value a x + t * (a ⬝ᵥ d : ℤ) := by
  unfold value dotProduct
  rw [Int.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul]
  ring

theorem replace_det (M : Matrix I I ℤ) (a : I → ℤ) (i : I) :
    (M.updateRow i a).det = a ⬝ᵥ (fun j => M.adjugate j i) := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,dotProduct_comm]
  rfl

theorem direction (M : Matrix I I ℤ) (h : M.det ≠ 0) (i m : I) :
    ∃ d : I → ℤ, 0 ≤ d m ∧ d ≠ 0 ∧
      (∀ j, j ≠ i → M j ⬝ᵥ d = 0) ∧ (∀ a, 0 < a ⬝ᵥ d → (M.updateRow i a).det ≠ 0) := by
  let v (j : I) := M.adjugate j i
  have nz : v ≠ 0 := by
    intro q
    have k := replace_det M (M i) i
    rw [updateRow_eq_self] at k
    change M.det = M i ⬝ᵥ v at k
    rw [q,dotProduct_zero] at k
    exact h k
  have off (j) (ne : j ≠ i) : M j ⬝ᵥ v = 0 := by
    change (M * M.adjugate) j i = 0
    simp [mul_adjugate,ne]
  rcases le_total 0 (v m) with p|p
  · exact ⟨v,p,nz,off,fun a q => by rw [replace_det]; exact q.ne'⟩
  refine ⟨-v,neg_nonneg.mpr p,neg_ne_zero.mpr nz,?_,?_⟩
  · intro j ne
    rw [dotProduct_neg,off j ne,neg_zero]
  intro a q
  rw [dotProduct_neg] at q
  rw [replace_det]
  exact (neg_pos.mp q).ne

end MatchingRatio.Linear
