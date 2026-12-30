module

public import SelectBudget.Deficit

@[expose] public section
open Finset
open Real
open scoped Classical
noncomputable section

namespace SelectBudget


private lemma slope (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    (A + k*(A-B))*B^k ≤ A^(k+1) := by
  induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ B, pow_succ A (k+1)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hA)
      nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)
        (sq_nonneg (A-B))) (pow_nonneg hB k)]


private lemma tangent (x A B n : ℝ) (k : ℕ)
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : (k:ℝ) ≤ n) (hn : x - A = n * (A-B)) :
    x*B^k ≤ (x-k*(A-B))*A^k := by
  have hL : 0 ≤ x-k*(A-B) := by
    by_cases h : B ≤ A
    · nlinarith
    · nlinarith [show 0 ≤ (k:ℝ) by positivity]
  have h : x*A ≤ (x-k*(A-B)) * (A+k*(A-B)) := by
    have aux := mul_nonneg (mul_nonneg (show 0 ≤ (k:ℝ) by positivity)
      (sub_nonneg.mpr hk)) (sq_nonneg (A-B))
    linarith only [aux, congrArg (fun y : ℝ => y * k * (A-B)) hn]
  by_cases h0 : A = 0
  · have : x = 0 := by
      have hn0 : 0 ≤ n := le_trans (by positivity) hk
      nlinarith
    rw [this] at hL ⊢
    rw [zero_mul]
    exact mul_nonneg hL (pow_nonneg hA _)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hA (Ne.symm h0))
  have u := mul_le_mul_of_nonneg_right h (pow_nonneg hB k)
  have v := mul_le_mul_of_nonneg_left (slope A B hA hB k) hL
  rw [pow_succ] at v
  linarith only [u,v]

/-- Sampling without replacement bounds the expected product by a power. See `lem:product`. -/
theorem meanProduct {V : Type} (f : V → ℝ) (s : Finset V)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : k ≤ s.card) :
    draw f s k ≤ ((∑ i ∈ s, f i) / (s.card : ℝ))^k := by
  induction k generalizing s with
  | zero => simp [draw]
  | succ k ih =>
    by_cases h0 : k = 0
    · simp [h0, draw]
    have hs : 1 < s.card := by omega
    let n := (s.card:ℝ)-1
    have hn : 0 < n := sub_pos.mpr (by exact_mod_cast hs)
    have hc : 0 < (s.card:ℝ) := by positivity
    let A := (∑ i ∈ s, f i) / (s.card:ℝ)
    have hA : 0 ≤ A := div_nonneg (sum_nonneg hf) hc.le
    have sa : ∑ i ∈ s, f i = s.card * A := by
      unfold A
      field_simp
    let B := fun i => (∑ j ∈ s.erase i, f j) / ((s.erase i).card:ℝ)
    have rel : ∀ i ∈ s, f i - A = n * (A-B i) := by
      intro i hi
      have he : ((s.erase i).card:ℝ) = n := by
        rw [card_erase_of_mem hi, Nat.cast_sub (by omega)]
        simp [n]
      have hb : n * B i = (∑ j ∈ s, f j) - f i := by
        unfold B
        rw [he, sum_erase_eq_sub hi]
        field_simp
      unfold n at hb ⊢
      linarith only [hb,sa]
    have sumZero : ∑ i ∈ s, (A-B i) = 0 := by
      apply (mul_eq_zero.mp (show n * ∑ i ∈ s, (A-B i) = 0 from ?_)).resolve_left hn.ne'
      rw [mul_sum, sum_congr rfl (fun i hi => (rel i hi).symm), sum_sub_distrib, sum_const,
        nsmul_eq_mul, sa, sub_self]
    rw [draw, div_le_iff₀ hc]
    calc
      _ ≤ ∑ i ∈ s, (f i - k*(A-B i))*A^k := by
        apply sum_le_sum
        intro i hi
        have hf' : ∀ x ∈ s.erase i, 0 ≤ f x := fun x hx => hf x (mem_of_mem_erase hx)
        have hk' : k ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
        apply le_trans (mul_le_mul_of_nonneg_left (ih _ hf' hk') (hf i hi))
        have hb : 0 ≤ B i := div_nonneg (sum_nonneg hf') (Nat.cast_nonneg _)
        apply tangent (f i) A (B i) n k (hf i hi) hA hb _ (rel i hi)
        unfold n
        exact le_sub_iff_add_le.mpr (by exact_mod_cast hk)
      _ = _ := by
        rw [← sum_mul, sum_sub_distrib, ← mul_sum, sumZero, mul_zero, sub_zero]
        nth_rw 1 [sa]
        change s.card * A * A^k = A^(k+1) * s.card
        ring

/-- The total marked fraction gives an exponential avoidance bound. See `lem:nomarks`. -/
theorem noMarks {V : Type} (q : V → ℝ) (s : Finset V)
    (hq : ∀ i ∈ s, q i ≤ 1) (k : ℕ) (hk : k ≤ s.card) :
    draw (fun i => 1 - q i) s k ≤ exp (-(k:ℝ) * (∑ i ∈ s, q i) / s.card) := by
  have hf : ∀ i ∈ s, 0 ≤ 1-q i := fun i hi => sub_nonneg.mpr (hq i hi)
  refine le_trans (meanProduct _ _ hf k hk) ?_
  by_cases hs : s.card = 0
  · have h0 : k = 0 := by omega
    simp [h0]
  rw [show -(k:ℝ) * (∑ i ∈ s, q i) / s.card =
    k * (-(∑ i ∈ s, q i) / s.card) by ring, exp_natCast_mul]
  refine pow_le_pow_left₀ (div_nonneg (sum_nonneg hf) (by positivity)) ?_ _
  refine le_trans ?_ (add_one_le_exp _)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self (by positivity)]
  exact le_of_eq (by ring)

end SelectBudget
