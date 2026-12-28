module

public import TopLine.Transfer

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopLine


/-- A pointwise comparison for normalized falling factorials. See `lem:factorials`. -/
theorem factorials (k : ℕ) (p M : ℝ) (hp : 1 ≤ p) (hm : 1 ≤ M) :
    firstMoment p k + secondMoment p k ≤
      30*M^2 + 2*thirdMoment p k/M := by
  have p0 : 0 < p := by linarith
  have M0 : 0 < M := by linarith
  have k0 : 0 ≤ (k:ℝ) := by positivity
  by_cases h : (p+2)*M ≤ (k:ℝ)-2
  · have h1 : p+1 ≤ (k:ℝ)-1 := by nlinarith
    have h2 : firstMoment p k ≤ secondMoment p k := by
      unfold firstMoment secondMoment
      field_simp
      nlinarith
    have h3 : secondMoment p k * M ≤ thirdMoment p k := by
      unfold secondMoment thirdMoment
      field_simp
      have hh := mul_le_mul_of_nonneg_left h
        (show 0 ≤ (k:ℝ)*((k:ℝ)-1) from mul_nonneg k0 (by linarith))
      linarith
    linarith [(le_div_iff₀ M0).mpr h3, show 2*thirdMoment p k/M =
      2*(thirdMoment p k/M) by ring, sq_nonneg M]
  · have h1 : (k:ℝ) ≤ 5*M*p := by nlinarith
    have h2 : firstMoment p k ≤ 5*M := (div_le_iff₀ p0).mpr h1
    have h3 : secondMoment p k ≤ 25*M^2 := by
      unfold secondMoment
      apply (div_le_iff₀ (by positivity : 0 < p*(p+1))).mpr
      have hh : (k:ℝ)^2 ≤ (5*M*p)^2 := by gcongr
      linarith [show 0 ≤ M^2*p by positivity]
    have h4 : 0 ≤ thirdMoment p k := by
      unfold thirdMoment
      by_cases hk : 2 ≤ k
      · have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
        have a : 0 ≤ (k:ℝ)-1 := by linarith
        have b : 0 ≤ (k:ℝ)-2 := by linarith
        positivity
      · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> norm_num
    nlinarith [show 0 ≤ 2*thirdMoment p k/M by positivity]

/-- The pointwise bound passes to arbitrary nonnegative finite weights. See `lem:moments`. -/
theorem moments {ι : Type} [Fintype ι] (k : ι → ℕ) (w : ι → ℝ) (p M : ℝ)
    (hp : 1 ≤ p) (hm : 1 ≤ M) (hw : ∀ i, 0 ≤ w i)
    (h : (∑ i, w i * thirdMoment p (k i)) ≤ 2 * M^3 * ∑ i, w i) :
    (∑ i, w i * (firstMoment p (k i) + secondMoment p (k i))) ≤
      34*M^2 * ∑ i, w i := by
  have M0 : 0 < M := by linarith
  apply le_of_mul_le_mul_left _ M0
  calc
    _ ≤ 30*M^3 * (∑ i, w i) + 2 * (∑ i, w i * thirdMoment p (k i)) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (factorials (k i) p M hp hm)
        (mul_nonneg M0.le (hw i))
      have div : M * (2*thirdMoment p (k i)/M) = 2*thirdMoment p (k i) := by field_simp
      linear_combination hh + w i * div
    _ ≤ M * (34*M^2 * ∑ i, w i) := by linarith

/-- The gamma mixture satisfies the limiting moment recurrence. See `lem:mixture`. -/
theorem mixture (m : ℝ) (hm : 0 < m) (j : ℕ) :
    model m 0 = 1 ∧ model m (j+1) = shift (m+3*j) * model m j := by
  constructor
  · simp [model]
    linarith
  · unfold model shift
    rw [show 2*(j+1) = 2*j+1+1 by omega, prod_range_succ, prod_range_succ, pow_succ]
    push_cast
    field_simp
    ring

end TopLine
