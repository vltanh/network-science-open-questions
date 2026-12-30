module

public import Pitch.Flow

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


/-- A lexicographic optimum pins each member under a lexicographic mixture bound. See `lem:mix`. -/
theorem mixCriterion {I A : Type} [LinearOrder I] [Fintype I] [Fintype A]
    (x : I → ℝ) (y : A → I → ℝ) (w : A → ℝ)
    (hw : ∀ a, 0 < w a) (hs : ∑ a, w a = 1)
    (hc : ¬ earlier x (fun i => ∑ a, w a * y a i))
    (hl : ∀ a, ¬ earlier (y a) x) :
    ∀ a, y a = x := by
  by_contra hn
  obtain ⟨a, ha⟩ := not_forall.mp hn
  have h : (univ.filter (fun i => ∃ b, y b i ≠ x i)).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    exact ⟨j, mem_filter.mpr ⟨mem_univ _,a,hj⟩⟩
  obtain ⟨i,hi,small⟩ := exists_min_image _ id h
  obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
  have le : ∀ c, x i ≤ y c i := by
    intro c
    by_contra! h'
    apply hl c
    refine ⟨i, h', ?_⟩
    intro j hj
    by_contra neq
    exact (not_le.mpr hj) (small j (mem_filter.mpr ⟨mem_univ _,c,neq⟩))
  have bad : (∑ j, w j * x i) < ∑ j, w j * y j i := by
    apply sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left (le j) (hw j).le
    · exact ⟨b, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (le b) (Ne.symm hb)) (hw b)⟩
  rw [← sum_mul,hs,one_mul] at bad
  apply hc
  refine ⟨i,bad,?_⟩
  intro j hj
  have he : ∀ c, y c j = x j := by
    intro c
    by_contra neq
    exact (not_le.mpr hj) (small j (mem_filter.mpr ⟨mem_univ _,c,neq⟩))
  simp_rw [he]
  rw [← sum_mul,hs,one_mul]

/-- Componentwise prefix bounds suffice. See `lem:priority`. -/
theorem lexSupport {I A : Type} [LinearOrder I] [Fintype I] [Fintype A]
    (x : I → ℝ) (y : A → I → ℝ) (w : A → ℝ)
    (hw : ∀ a, 0 < w a) (hs : ∑ a, w a = 1)
    (hc : ∀ i, ∑ a, w a * y a i ≤ x i)
    (hl : ∀ a, ¬ earlier (y a) x) :
    ∀ a, y a = x := by
  apply mixCriterion x y w hw hs _ hl
  rintro ⟨i,h,_⟩
  exact (not_lt.mpr (hc i)) h

/-- A common block price dominates decreasing weights on ordered rates. See `lem:block`. -/
theorem blockPrice {I : Type} [Fintype I] (r w a : I → ℝ) (i j : I)
    (hw : ∀ k, 0 ≤ w k) (ha : ∀ k, 0 ≤ a k)
    (hs : ∑ k, w k = ∑ k, a k)
    (hl : ∀ k, r i ≤ r k) (hu : ∀ k, r k ≤ r j)
    (h : (∑ k, w k) - w i ≤ a j) :
    ∑ k, w k * r k ≤ ∑ k, a k * r k := by
  have h1 : w i * (r j - r i) ≤ ∑ k, w k * (r j - r k) :=
    single_le_sum (fun k _ => mul_nonneg (hw k) (sub_nonneg.mpr (hu k))) (mem_univ _)
  have h2 : a j * (r j - r i) ≤ ∑ k, a k * (r k - r i) :=
    single_le_sum (fun k _ => mul_nonneg (ha k) (sub_nonneg.mpr (hl k))) (mem_univ _)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h1 h2
  have h3 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hl j))
  rw [hs] at h1 h3
  linarith

/-- A threshold allocation gives the greatest capacity charge reduction. See `lem:greedy`. -/
theorem optimalSpend {E : Type} [Fintype E] (r d x y : E → ℝ) (B h : ℝ)
    (hh : 0 ≤ h)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ d e) (hb : ∑ e, y e ≤ B)
    (ht : ∀ e, (h < r e → x e = d e) ∧ (r e < h → x e = 0))
    (hs : h = 0 ∨ ∑ e, x e = B) :
    ∑ e, r e * y e ≤ ∑ e, r e * x e := by
  have edge : ∀ e, r e * y e - h * y e ≤ r e * x e - h * x e := by
    intro e
    rcases lt_trichotomy h (r e) with hlt|he|hgt
    · rw [(ht e).1 hlt]
      linarith [mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (hy e).2)]
    · simp [he]
    · rw [(ht e).2 hgt]
      linarith [mul_nonneg (sub_nonneg.mpr hgt.le) (hy e).1]
  have z := sum_le_sum (s := univ) (fun e _ => edge e)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at z
  rcases hs with hh0|hB
  · rw [hh0] at z
    linarith
  · rw [hB] at z
    linarith [mul_le_mul_of_nonneg_left hb hh]

end Pitch
