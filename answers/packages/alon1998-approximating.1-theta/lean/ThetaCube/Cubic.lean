module

public import ThetaCube.Tensor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



/-- The triangle-free condition fixes a weighted sum of squared errors. See `lem:cube`. -/
theorem cubic {V : Type} (S : Finset V) (M : V → V → ℝ) (a : V → ℝ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 1)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      M i j * M i k * M j k = 0) :
    (∑ i ∈ S, a i * ((∑ j ∈ S, ∑ k ∈ S,
         a j * a k * M i j * M i k * M j k) -
         3*a i*(∑ j ∈ S, a j * (M i j)^2) + (3/2*a i)^2)) =
      (∑ i ∈ S, a i^3)/4 := by
  classical
  have hE (i : V) (hi : i ∈ S) :
      a i * (∑ j ∈ S, ∑ k ∈ S, a j * a k * M i j * M i k * M j k) =
      (∑ j ∈ S, a i * a j^2 * M i j^2) +
        2*a i^2*(∑ j ∈ S, a j * (M i j)^2) - 2*a i^3 := by
    have h0 (j : V) (hj : j ∈ S) (k : V) (hk : k ∈ S) :
        a j * a k * M i j * M i k * M j k =
        (if j = k then a j^2 * M i j^2 else 0) +
          (if j = i then a i * a k * M i k^2 else 0) +
          (if k = i then a i * a j * M i j^2 else 0) -
          (if j = i then if k = i then 2*a i^2 else 0 else 0) := by
      by_cases hj' : j = i
      · subst j
        by_cases hk' : k = i
        · subst k; simp only [hd,ite_true]; ring
        · simp only [hd,ite_true,ite_eq_right hk',ite_eq_right (Ne.symm hk')]; ring
      by_cases hk' : k = i
      · subst k
        simp only [ite_eq_right hj',hd,ite_true,hs j i]
        ring
      by_cases h : j = k
      · subst k
        simp only [ite_eq_right hj',hd,ite_true]
        ring
      simp only [ite_eq_right h,ite_eq_right hj',ite_eq_right hk',add_zero,sub_zero]
      linear_combination a j * a k * ht i hi j hj k hk (Ne.symm hj') (Ne.symm hk') h
    rw [sum_congr rfl fun j hj => sum_congr rfl fun k hk => h0 j hj k hk]
    simp only [sum_sub_distrib,sum_add_distrib]
    have aux (f : V → ℝ) : (∑ j ∈ S, ∑ k ∈ S, if j = i then f k else 0) = ∑ k ∈ S, f k := by
      rw [sum_comm]
      simp [hi]
    rw [aux,aux]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq',ite_eq_left hi]
    have h1 : (∑ j ∈ S, if j ∈ S then a j^2*M i j^2 else 0) =
        ∑ j ∈ S, a j^2*M i j^2 := sum_congr rfl fun j hj => ite_eq_left hj
    rw [h1]
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  have hh (i : V) (hi : i ∈ S) :
      a i * ((∑ j ∈ S, ∑ k ∈ S, a j * a k * M i j * M i k * M j k) -
          3*a i*(∑ j ∈ S, a j * (M i j)^2) + (3/2*a i)^2) =
      (∑ j ∈ S, a i * a j^2 * M i j^2) -
      (∑ j ∈ S, a j * a i^2 * M j i^2) + (a i)^3/4 := by
    rw [mul_add, mul_sub,hE i hi]
    simp only [Finset.mul_sum]
    have he (j : V) : a j * a i^2 * M j i^2 = a i^2 * (a j*M i j^2) := by
      rw [hs j i];ring
    simp only [he,← Finset.mul_sum]
    ring
  rw [sum_congr rfl hh,sum_add_distrib,sum_sub_distrib,sum_comm]
  rw [sub_self,zero_add]
  simp only [div_eq_mul_inv,←sum_mul]

/-- A directional lower bound follows from a weighted square. See `lem:dir`. -/
theorem direction {V : Type} (S : Finset V) (a w b : V → ℝ) (d Y : ℝ) (hD : 0 ≤ d)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ d)
    (hw : Y = ∑ i ∈ S, a i * (w i)^2)
    (hb : Y^2 ≤ ∑ i ∈ S, a i * w i * b i) :
    (max (Y-3/2*d) 0)^3 ≤ ∑ i ∈ S, a i * (b i - 3/2*a i*w i)^2 := by
  have hn (i : V) (hi : i ∈ S) : 0 ≤ a i := (ha i hi).1
  let z (i : V) := b i - 3/2*a i*w i
  have he : 0 ≤ ∑ i ∈ S, a i * (z i)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hn i hi) (sq_nonneg _)
  by_cases h : Y-3/2*d ≤ 0
  · rw [max_eq_right h]
    simpa using he
  rw [max_eq_left (le_of_not_ge h)]
  have hd : 0 ≤ Y := hw.trans_ge (sum_nonneg fun i hi => mul_nonneg (hn i hi) (sq_nonneg _))
  have hs : Y*(Y-3/2*d) ≤ ∑ i ∈ S, a i * w i * z i := by
    have hl : (∑ i ∈ S, a i * w i * b i) - 3/2*d*Y ≤
        ∑ i ∈ S, a i * w i * z i := by
      rw [hw,Finset.mul_sum,←sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      unfold z
      nlinarith [mul_le_mul_of_nonneg_right (ha i hi).2
        (mul_nonneg (hn i hi) (sq_nonneg (w i)))]
    linarith
  let t := Y-3/2*d
  have ht : 0 ≤ t := le_of_not_ge h
  have h2 : 2*t*(∑ i ∈ S, a i*w i*z i) - t^2*(∑ i ∈ S, a i*(w i)^2) ≤
      ∑ i ∈ S, a i*(z i)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    nlinarith [mul_nonneg (hn i hi) (sq_nonneg (z i - t*w i))]
  rw [← hw] at h2
  refine le_trans ?_ h2
  change t^3 ≤ _
  have ht' : t ≤ Y := by unfold t;linarith
  change Y*t ≤ _ at hs
  nlinarith [mul_le_mul_of_nonneg_left hs ht,mul_le_mul_of_nonneg_left ht' (sq_nonneg t)]

/-- The product in the cubic constraint is maximal at squared first coordinate one sixth. See `lem:optimize`. -/
theorem optimize (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^3+y^3 ≤ x/4) :
    432*(x*y)^3 ≤ 1 := by
  rcases hy.eq_or_lt with hy0|hy'
  · simp [← hy0]
  have hl : 0 ≤ (12*x^2+1)*(6*x^2-1)^2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hx 3), pow_nonneg hy'.le 3]

end ThetaCube
