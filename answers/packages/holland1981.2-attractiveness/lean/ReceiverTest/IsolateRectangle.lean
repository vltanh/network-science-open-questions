module

public import ReceiverTest.IsolateBernoulli

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ}

structure Rect (n : ℕ) where
  u : Fin n → ℝ
  d : Fin n → ℝ
  k : ℝ
  m : ℝ
  hm : 1 ≤ m
  row : ∀ i, u i = 0 ∨ u i = 1
  col : ∀ i, d i = 0 ∨ d i = 1
  disj : ∀ i, u i = 0 ∨ d i = 0
  su : ∑ i, u i = k
  sd : ∑ i, d i = m

namespace Rect

variable (R : Rect n)

def w (i j) := R.u i * R.d j

lemma pos : 0 < R.m := zero_lt_one.trans_le R.hm

lemma w_bit (i j) : R.w i j = 0 ∨ R.w i j = 1 := by
  rcases R.row i with h|h <;> rcases R.col j with g|g <;> simp [w,h,g]

lemma w_nonneg (i j) : 0 ≤ R.w i j := by
  rcases R.w_bit i j with h|h <;> simp [h]

lemma diag (i) : R.w i i = 0 := mul_eq_zero.mpr (R.disj i)

lemma reverse_zero {i j} (h : R.w i j = 1) : R.w j i = 0 := by
  rcases R.disj i with hi|hi
  · simp [w,hi] at h
  simp [w,hi]

lemma total : (∑ i, ∑ j, R.w i j) = R.k * R.m := by
  simp only [w,← mul_sum,R.sd,← sum_mul,R.su]

lemma log_sum (r t : Fin n → ℝ) (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) :
    (∑ i, ∑ j, R.w i j * Real.log (r i*t j)) =
      R.m * ∑ i, R.u i * Real.log (r i) + R.k * ∑ j, R.d j * Real.log (t j) := by
  have h (i j) : R.w i j * Real.log (r i*t j) =
      R.d j * (R.u i * Real.log (r i)) + R.u i * (R.d j * Real.log (t j)) := by
    rw [Real.log_mul (hr i).ne' (ht j).ne']
    unfold w
    ring
  simp only [h,sum_add_distrib,← sum_mul,← mul_sum,R.su,R.sd]

lemma log_compare (r t : Fin n → ℝ) (a : ℝ)
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    (∑ i, ∑ j, R.w i j * Real.log (1+r i*t j)) ≤
      off (fun i j => Real.log (1+r i*t j+r j*t i+a*(r i*t j)*(r j*t i)))/2 := by
  let f := fun i j => R.w i j * Real.log (1+r i*t j)
  have hdiag : ∑ i, f i i = 0 := by simp [f,R.diag]
  have hpair (i j) : f i j + f j i ≤
      Real.log (1+r i*t j+r j*t i+a*(r i*t j)*(r j*t i)) := by
    have h₁ := mul_pos (hr i) (ht j)
    have h₂ := mul_pos (hr j) (ht i)
    have h₃ := mul_pos (mul_pos ha h₁) h₂
    unfold f
    rcases R.w_bit i j with he|he
    · rw [he,zero_mul,zero_add]
      rcases R.w_bit j i with h'|h'
      · rw [h',zero_mul]
        exact Real.log_nonneg (by linarith)
      rw [h',one_mul]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [he,R.reverse_zero he,one_mul,zero_mul,add_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have h : off (fun i j => f i j + f j i) ≤
      off (fun i j => Real.log (1+r i*t j+r j*t i+a*(r i*t j)*(r j*t i))) := by
    unfold off
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    exact hpair i j
  rw [offAdd,reverse f] at h
  change (∑ i, ∑ j, f i j) ≤ _
  rw [mainDiagonal,hdiag]
  linarith

lemma upper (r t : Fin n → ℝ) (a : ℝ)
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    likelihood R.u (fun j => R.k/R.m*R.d j) 0 r t a ≤ R.k*value R.m := by
  have h (i j) : R.w i j * Real.log (r i*t j) -
      R.m * (R.w i j * Real.log (1+r i*t j)) ≤ R.w i j * value R.m := by
    rw [mul_left_comm R.m,← mul_sub]
    exact mul_le_mul_of_nonneg_left (bernoulli_max R.hm (mul_pos (hr _) (ht _))) (R.w_nonneg _ _)
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,R.total,R.log_sum r t hr ht] at hs
  have hd : (∑ j, R.k/R.m*R.d j*Real.log (t j)) =
      R.k/R.m*∑ j, R.d j*Real.log (t j) := by simp only [mul_assoc,mul_sum]
  apply le_of_mul_le_mul_left _ R.pos
  unfold likelihood
  rw [hd,zero_mul,add_zero,mul_sub,mul_add,← mul_assoc R.m (R.k / R.m),
    mul_div_cancel₀ _ R.pos.ne']
  linarith only [hs,mul_le_mul_of_nonneg_left (R.log_compare r t a hr ht ha) R.pos.le]

lemma independent_fit (z : ℝ) :
    independent R.u R.d R.u (fun j => R.d j*z) =
      R.m*Real.log z - R.k*R.m*Real.log (1+z) := by
  have hu (i) : R.u i * Real.log (R.u i) = 0 := by
    rcases R.row i with h|h <;> simp [h]
  have hd (j) : R.d j * Real.log (R.d j*z) = R.d j * Real.log z := by
    rcases R.col j with h|h <;> simp [h]
  have he (i j) : Real.log (1+R.u i*(R.d j*z)) = R.w i j * Real.log (1+z) := by
    rw [← mul_assoc]
    change Real.log (1+R.w i j*z) = _
    rcases R.w_bit i j with h|h <;> simp [h]
  have hf : (∑ i, ∑ j, R.w i j * Real.log (1+z)) = R.k*R.m*Real.log (1+z) := by
    simp only [← sum_mul,R.total]
  rw [mainDiagonal] at hf
  simp only [R.diag,zero_mul,sum_const_zero,add_zero] at hf
  simp only [independent,hu,hd,he,sum_const_zero,zero_add,← sum_mul,R.sd,hf]

end Rect

end

end ReceiverTest.Isolate
