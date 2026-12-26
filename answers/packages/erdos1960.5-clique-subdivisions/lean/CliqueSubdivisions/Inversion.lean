module

public import CliqueSubdivisions.Weights

/-! A finite binomial inversion bound on a specified event. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section




private theorem alternating (x r : ℕ) :
    (∑ i ∈ range (r+1), (-1 : ℝ)^i * (x+1).choose i) =
      (-1 : ℝ)^r * x.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
    ring

private theorem alternating_error (x r : ℕ) :
    |(∑ i ∈ range r, (-1 : ℝ)^i * x.choose i) - (if x=0 then (1:ℝ) else 0)| ≤
      x.choose r := by
  cases r with
  | zero =>
    by_cases h : x=0 <;> simp [h]
  | succ r =>
    cases x with
    | zero =>
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
      · simp
      · intro b _ hb
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
    | succ x =>
      rw [alternating]
      simp only [Nat.succ_ne_zero,↓reduceIte,sub_zero,abs_mul,abs_pow,abs_neg,
        abs_one,one_pow,one_mul,Nat.abs_cast]
      rw [Nat.choose_succ_succ]
      exact_mod_cast Nat.le_add_right _ _

private theorem binomial_id (x j i : ℕ) :
    ((j+i).choose j : ℝ) * x.choose (j+i) = (x.choose j : ℝ) * (x-j).choose i := by
  rw [mul_comm]
  exact_mod_cast (by simpa using
    (Nat.choose_mul (n:=x) (k:=j+i) (Nat.le_add_right j i)) :
    x.choose (j+i) * (j+i).choose j = x.choose j * (x-j).choose i)

theorem inversion_error (x j r : ℕ) :
    |inversion j r (fun i => (x.choose i : ℝ)) - (if x=j then (1:ℝ) else 0)| ≤
      ((j+r).choose j : ℝ) * x.choose (j+r) := by
  have h1 : inversion j r (fun i => (x.choose i : ℝ)) =
      (x.choose j : ℝ) * ∑ i ∈ range r, (-1 : ℝ)^i * (x-j).choose i := by
    unfold inversion
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,binomial_id,mul_left_comm]
  have h2 : (if x=j then (1:ℝ) else 0) =
      (x.choose j : ℝ) * (if x-j=0 then 1 else 0) := by
    rcases lt_trichotomy x j with h|h|h
    · simp [Nat.choose_eq_zero_of_lt h,h.ne]
    · simp [h]
    · simp [h.ne',show x-j ≠ 0 by omega]
  rw [h1,h2,← mul_sub,abs_mul,Nat.abs_cast,binomial_id]
  exact mul_le_mul_of_nonneg_left (alternating_error _ _) (Nat.cast_nonneg _)

variable {Ω : Type} [Fintype Ω]

/-- The error in truncated inversion is bounded by the first omitted
binomial moment, with its combinatorial factor. -/
theorem moment_error (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (j r : ℕ) :
    |inversion j r (moment w B X) - prob w (fun x => B x ∧ X x = j)| ≤
      ((j+r).choose j : ℝ) * moment w B X (j+r) := by
  have h1 : inversion j r (moment w B X) =
      ∑ x, if B x then w x * inversion j r (fun i => ((X x).choose i : ℝ)) else 0 := by
    unfold inversion moment
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases hb : B x
    · simp only [hb,↓reduceIte]
      apply sum_congr rfl
      intro i _
      ring
    · simp [hb]
  rw [h1,prob,← sum_sub_distrib,moment,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  by_cases hb : B x
  · simp only [hb,↓reduceIte,true_and]
    have hh : (if X x = j then w x else 0) =
        w x * (if X x = j then (1:ℝ) else 0) := by split <;> simp
    rw [hh,← mul_sub,abs_mul,abs_of_nonneg (hw x),mul_left_comm
      (((j+r).choose j : ℝ)) (w x)]
    exact mul_le_mul_of_nonneg_left (inversion_error _ _ _) (hw x)
  · simp [hb]

end

end CliqueSubdivisions
