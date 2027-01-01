module

public import CliqueSubdivisions.ForestEGF

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Free

/-- Exponential coefficients with logarithmic derivative coefficients d. -/
def coeff (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | b+1 => (∑ t ∈ range (b+1), d t * coeff d (b-t)) / (b+1:ℝ)
termination_by b => b
decreasing_by omega

lemma coeff_step (d : ℕ → ℝ) (b : ℕ) :
    (b+1:ℝ) * coeff d (b+1) = ∑ t ∈ range (b+1), d t * coeff d (b-t) := by
  rw [coeff, mul_div_cancel₀ _ (by positivity)]

lemma coeff_nonneg {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (b : ℕ) :
    0 ≤ coeff d b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp [coeff]
    | succ b =>
      rw [coeff]
      exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (hd _) (ih _ (by omega))) (by positivity)

def prefixSum (d : ℕ → ℝ) (b : ℕ) := ∑ i ∈ range (b+1), coeff d i

/-- Taking partial sums adds one to every coefficient of the logarithmic derivative. -/
lemma prefixSum_step (d : ℕ → ℝ) (b : ℕ) :
    (b+1:ℝ) * prefixSum d (b+1) =
      ∑ t ∈ range (b+1), (d t + 1) * prefixSum d (b-t) := by
  induction b with
  | zero => simp [prefixSum, sum_range_succ, coeff, add_comm]
  | succ b ih =>
    have h (j : ℕ) : prefixSum d (j+1) = prefixSum d j + coeff d (j+1) := by
      rw [prefixSum, prefixSum, sum_range_succ]
    have h₁ :
        (∑ t ∈ range (b+1+1), (d t + 1) * prefixSum d (b+1-t)) =
        (∑ t ∈ range (b+1), (d t + 1) * prefixSum d (b-t)) +
        ∑ t ∈ range (b+1+1), (d t + 1) * coeff d (b+1-t) := by
      rw [sum_range_succ, sum_range_succ (fun t => (d t + 1) * coeff d (b+1-t)),
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro t ht
        rw [show b+1-t = b-t+1 by have := mem_range.mp ht; omega,h,mul_add]
      simp [prefixSum]
    rw [h₁, ← ih]
    simp_rw [add_mul, one_mul, sum_add_distrib]
    have hr := sum_range_reflect (coeff d) (b+1+1)
    rw [Nat.add_sub_cancel] at hr
    rw [← coeff_step d (b+1), hr]
    rw [h (b+1)]
    unfold prefixSum
    push_cast
    ring

lemma coeff_compare {d f r : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hd : ∀ t, d t ≤ r t + 1) (hf : ∀ t, 0 ≤ f t) (h₀ : f 0 = 1)
    (hs : ∀ b : ℕ, (b+1:ℝ) * f (b+1) = ∑ t ∈ range (b+1), d t * f (b-t)) (b : ℕ) :
    f b ≤ prefixSum r b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp [prefixSum, h₀, coeff]
    | succ b =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < b+1 by positivity)
      rw [hs, prefixSum_step]
      exact sum_le_sum fun t _ => mul_le_mul (hd t) (ih _ (by omega)) (hf _)
        (add_nonneg (hr t) zero_le_one)

lemma prefixSum_mono {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) :
    Monotone (prefixSum d) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun j _ _ => coeff_nonneg hd j)

def potential (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :=
  ∑ t ∈ range B, d t * z^(t+1) / (t+1:ℝ)

def logSlope (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :=
  ∑ t ∈ range B, d t * z^t

def polynomial (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :=
  ∑ b ∈ range (B+1), coeff d b * z^b

def polySlope (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :=
  ∑ b ∈ range B, ((b+1:ℝ)*coeff d (b+1)) * z^b

lemma potential_deriv (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :
    HasDerivAt (potential d B) (logSlope d B z) z := by
  refine HasDerivAt.fun_sum (fun t _ => ?_)
  convert (((hasDerivAt_pow (t+1) z).const_mul (d t)).div_const (t+1:ℝ)) using 1
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

lemma polynomial_deriv (d : ℕ → ℝ) (B : ℕ) (z : ℝ) :
    HasDerivAt (polynomial d B) (polySlope d B z) z := by
  let g (b : ℕ) := coeff d b * (b*z^(b-1))
  have hg : (∑ b ∈ range (B+1), g b) = polySlope d B z := by
    rw [sum_range_succ',show g 0 = 0 by simp [g],add_zero]
    apply sum_congr rfl
    intro b _
    unfold g
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  rw [← hg]
  exact HasDerivAt.fun_sum fun b _ => (hasDerivAt_pow b z).const_mul (coeff d b)

lemma polySlope_bound {d : ℕ → ℝ} {z : ℝ} (hd : ∀ t, 0 ≤ d t) (hz : 0 ≤ z) (B : ℕ) :
    polySlope d B z ≤ logSlope d B z * polynomial d B z := by
  have he : polySlope d B z = ∑ t ∈ range B,
      ∑ i ∈ range (B-t), (d t*z^t) * (coeff d i*z^i) := by
    rw [← sum_range_diag_flip B (fun t i => (d t*z^t) * (coeff d i*z^i))]
    unfold polySlope
    apply sum_congr rfl
    intro b _
    rw [coeff_step, sum_mul]
    apply sum_congr rfl
    intro t ht
    have h : t ≤ b := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [show z^b = z^t*z^(b-t) by rw [← pow_add,Nat.add_sub_of_le h]]
    ring
  rw [he, logSlope, sum_mul]
  apply sum_le_sum
  intro t _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun i _ _ => mul_nonneg (coeff_nonneg hd i) (pow_nonneg hz _)))
    (mul_nonneg (hd t) (pow_nonneg hz _))

lemma prefixSum_bound {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (B : ℕ) :
    prefixSum d B ≤ Real.exp (potential d B 1) := by
  let f (z : ℝ) := polynomial d B z * Real.exp (-potential d B z)
  have hf (z : ℝ) : HasDerivAt f
      ((polySlope d B z - logSlope d B z * polynomial d B z) * Real.exp (-potential d B z)) z := by
    have h := (polynomial_deriv d B z).mul (potential_deriv d B z).neg.exp
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hf z).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (polySlope_bound hd (interior_subset hz).1 B)) (Real.exp_pos _).le
  have h₀ : polynomial d B 0 = 1 := by
    rw [polynomial,sum_eq_single_of_mem 0 (by simp)]
    · simp [coeff]
    intro i _ hi
    simp [zero_pow hi]
  have h₁ : polynomial d B 1 = prefixSum d B := by simp [polynomial,prefixSum]
  have he := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  unfold f at he
  rw [h₁,h₀,show potential d B 0 = 0 by simp [potential],neg_zero,Real.exp_zero,one_mul,
    Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at he
  exact he

end Free

end

end CliqueSubdivisions.Forest
