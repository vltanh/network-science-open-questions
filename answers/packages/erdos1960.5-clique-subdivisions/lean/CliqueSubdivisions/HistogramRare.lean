module

public import CliqueSubdivisions.HistogramLaw

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {s R : ℕ} {p : Fin (R+1) → ℝ}

lemma rare_sum (s : ℕ) (hsum : ∑ i, p i = 1) : HasSum (rareMass s p) 1 := by
  have h : (∑ x : Fin s → Fin (R+1), ∏ j, p (x j)) = 1 := by rw [← Fintype.sum_pow, hsum, one_pow]
  rw [← h]
  unfold rareMass
  apply hasSum_sum
  intro x _
  have he := hasSum_ite_eq' (fun i : Fin R => counts x i.succ) (∏ j, p (x j))
  apply he.congr_fun
  intro y
  simp only [funext_iff, counts]

private lemma rare_total (x : Fin s → Fin (R+1)) {y : Fin R → ℕ}
    (h : ∀ i, counts x i.succ = y i) : counts x 0 + number y = s := by
  have ht := counts_sum x
  rw [Fin.sum_univ_succ] at ht
  simp only [h] at ht
  exact ht

private lemma rare_class (p : Fin (R+1) → ℝ) {y : Fin R → ℕ} (hy : number y ≤ s) :
    classMass s (fun i => s * p i) (extend (s-number y) y) = (s:ℝ)^s * rareMass s p y := by
  rw [classMass, rareMass, mul_sum]
  apply sum_congr rfl
  intro x _
  have he : counts x = extend (s-number y) y ↔
      ∀ i : Fin R, (univ.filter fun j => x j = i.succ).card = y i := by
    rw [counts_split]
    constructor
    · rintro ⟨_,h⟩ i
      exact congrFun h i
    · intro h
      have ht := rare_total x (y := y) h
      exact ⟨by omega, funext h⟩
  simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_ite, mul_zero]

private lemma rare_law (p : Fin (R+1) → ℝ) (s : ℕ) (y : Fin R → ℕ) :
    Real.exp (-(∑ j, s * p j)) * ((s:ℝ)^s * rareMass s p y) =
      if number y ≤ s then
        s.factorial * (poissonAtom (s * p 0) (s-number y) *
          poissonVector (fun i : Fin R => s * p i.succ) y)
      else 0 := by
  split
  · rename_i h
    have hk : ∑ i, extend (s-number y) y i = s := by
      rw [extend_sum]
      exact Nat.sub_add_cancel h
    rw [← rare_class p h, class_product _ _ _ hk, poissonVector, Fin.prod_univ_succ]
    simp only [extend, Fin.cons_zero, Fin.cons_succ]
    rfl
  · rename_i h
    have he : rareMass s p y = 0 := by
      apply sum_eq_zero
      intro x _
      refine ite_eq_right ?_
      intro hv
      have hx := rare_total x (y := y) hv
      omega
    rw [he, mul_zero, mul_zero]

private lemma rare_common (p : Fin (R+1) → ℝ) (s : ℕ) :
    ∃ c : ℝ, ∀ y, c * rareMass s p y = poissonVector (fun i : Fin R => s * p i.succ) y *
      lowLikelihood (s*p 0) s (number y) := by
  let m := poissonAtom (s*p 0) ⌊s*p 0⌋₊
  have hf : 0 < (s.factorial:ℝ) := by positivity
  refine ⟨Real.exp (-(∑ j, s * p j)) * (s:ℝ)^s / (s.factorial*m), fun y => ?_⟩
  rw [div_mul_eq_mul_div, mul_assoc, rare_law, lowLikelihood]
  split
  · unfold ratio m
    rw [mul_div_mul_left _ _ hf.ne', mul_comm (poissonAtom _ _), mul_div_assoc]
  rw [zero_div, mul_zero]

lemma rare_bound (hs : 0 < s) (hp : ∀ i, 0 ≤ p i) (hp₀ : 0 < p 0)
    (hsum : ∑ i, p i = 1) :
    variation (rareMass s p) (poissonVector (fun i : Fin R => s * p i.succ)) ≤
      (1 + s * (1 - p 0)) / (s * p 0) := by
  let a : Fin R → ℝ := fun i => s * p i.succ
  have ha (i : Fin R) : 0 ≤ a i := mul_nonneg (by positivity) (hp _)
  have h₀ : 0 < s * p 0 := by positivity
  have h₁ : ∑ i : Fin R, p i.succ = 1 - p 0 := by
    rw [Fin.sum_univ_succ] at hsum
    linarith
  have hc : shiftCost a (fun _ => -1) s (s*p 0) = (1+s*(1-p 0))/(s*p 0) := by
    simp only [shiftCost, a, neg_one_mul, sum_neg_distrib, neg_sq, one_pow, one_mul,
      ← mul_sum, h₁]
    ring
  obtain ⟨c,h⟩ := rare_common p s
  rw [← hc]
  refine variation_loss (vector_sum a) (rare_sum s hsum) ?_ c (shift_sum _ _ _ _) ?_
  · intro y
    apply sum_nonneg
    intro x _
    split
    · exact prod_nonneg fun _ _ => hp _
    exact le_rfl
  intro y
  rw [h]
  obtain ⟨_, hb, he⟩ := low_bounds h₀ s (number y)
  have hy := vector_nonneg ha y
  refine ⟨mul_le_of_le_one_right hy hb, ?_⟩
  rw [← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ hy
  simpa only [number, Nat.cast_sum, neg_one_mul, sum_neg_distrib, sub_eq_add_neg] using he

end Histogram

theorem rare_histogram (s R : ℕ) (p : Fin (R+1) → ℝ) (hs : 0 < s)
    (hp : ∀ i, 0 ≤ p i) (hp₀ : 0 < p 0) (hsum : ∑ i, p i = 1) :
    HasSum (rareMass s p) 1 ∧
      variation (rareMass s p) (poissonVector (fun i : Fin R => s * p i.succ)) ≤
        (1 + s * (1 - p 0)) / (s * p 0) := by
  exact ⟨Histogram.rare_sum s hsum, Histogram.rare_bound hs hp hp₀ hsum⟩

end

end CliqueSubdivisions
