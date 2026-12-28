module

public import RangeTail.Stop

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

open Real

private lemma lower (a b p : ℝ) (ha : 0 ≤ a) (hab : a*b < 1)
    (hp : 0 ≤ p) (hp' : p ≤ b) :
    exp (-(a / (1 - a*b)) * p) ≤ 1 - a*p := by
  have hu := mul_le_mul_of_nonneg_left hp' ha
  have hb := sub_pos.mpr hab
  have h := sub_pos.mpr (hu.trans_lt hab)
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  calc
    _ = (a*p / (1-a*p) + 1) * (1-a*p) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_comm (1-a*p)]
      apply mul_le_mul_of_nonneg_right _ h.le
      refine le_trans ?_ (add_one_le_exp _)
      rw [div_mul_eq_mul_div]
      gcongr

private lemma tangent (x t : ℝ) : (x - t + 1) * exp t ≤ exp x := by
  have h := add_one_le_exp (x - t)
  rwa [exp_sub, le_div_iff₀ (exp_pos _)] at h

/-- An exponential lower bound uses only the coordinate and time budgets. See `lem:profile`. -/
theorem profile_le {V : Type} [Fintype V] (p : V → ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a * b < 1)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1) :
    profile (Fintype.card V) m a b ≤ ∑ v, weight (p v) a m := by
  let N := Fintype.card V
  by_cases hn : N = 0
  · have := Fintype.card_eq_zero_iff.mp hn
    simp [profile]
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
  let d := a / (1-a*b)
  let x (v : V) := ∑ i ∈ range m, -d * p v i
  let t := -d * m / N
  have hd : 0 ≤ d := div_nonneg ha (sub_pos.mpr hab).le
  have hmass : ∑ v, ∑ i ∈ range m, p v i ≤ (m : ℝ) := by
    rw [sum_comm]
    simpa using sum_le_sum (s := range m) (fun i hi => hm i (mem_range.mp hi))
  have ht : (N : ℝ) * t ≤ ∑ v, x v := by
    simp only [t,x,← mul_sum]
    rw [mul_div_cancel₀ _ hn']
    exact mul_le_mul_of_nonpos_left hmass (neg_nonpos.mpr hd)
  calc
    _ ≤ ∑ v, (x v - t + 1) * exp t := by
      rw [← sum_mul, sum_add_distrib, sum_sub_distrib]
      change (N : ℝ) * exp t ≤ _
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sub_nonneg.mpr ht))
        (exp_pos _).le
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      refine (tangent _ _).trans ?_
      unfold x weight
      rw [exp_sum]
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
      intro i hi
      obtain ⟨h,h'⟩ := hp v i (mem_range.mp hi)
      exact lower a b _ ha hab h h'

end RangeTail
