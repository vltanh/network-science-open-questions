module

public import ReceiverTest.IsolateComparison

@[expose] public section

namespace ReceiverTest.Isolate

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

def value (m : ℝ) := -Real.log m + (m-1)*Real.log (1-1/m)

lemma value_one : value 1 = 0 := by simp [value]

lemma complement_pos {m : ℝ} (hm : 1 < m) : 0 < 1-1/m := by
  have hp : 0 < m := zero_lt_one.trans hm
  rw [sub_pos,div_lt_iff₀ hp,one_mul]
  exact hm

lemma bernoulli_max {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z) :
    Real.log z - m*Real.log (1+z) ≤ value m := by
  rcases hm.eq_or_lt with rfl|hm'
  · rw [value_one,one_mul,sub_nonpos]
    exact Real.log_le_log hz (le_add_of_nonneg_left zero_le_one)
  have hp : 0 < m := zero_lt_one.trans hm'
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < m*z/(1+z) by positivity)
  have hc := complement_pos hm'
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1/((1+z)*(1-1/m)) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hp.ne' hz.ne'] at h₁
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul (by positivity) hc.ne']
    at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hm'.le)
  have hi : m*z/(1+z) - 1 + (m-1)*(1/((1+z)*(1-1/m)) - 1) = 0 := by
    rw [show 1-1/m = (m-1)/m by field_simp]
    have : 0 < m-1 := by linarith
    field_simp
    ring
  unfold value
  linarith

lemma bernoulli_fit {m : ℝ} (hm : 1 < m) :
    Real.log (1/(m-1)) - m*Real.log (1+1/(m-1)) = value m := by
  have hp : 0 < m := zero_lt_one.trans hm
  have ht : 0 < m-1 := by linarith
  unfold value
  rw [show 1-1/m = (m-1)/m by field_simp,show 1+1/(m-1) = m/(m-1) by field_simp;ring]
  rw [Real.log_div one_ne_zero ht.ne',Real.log_div hp.ne' ht.ne',
    Real.log_div ht.ne' hp.ne',Real.log_one]
  ring

lemma row_tail {k n : ℝ} (hk : 0 ≤ k) (hn : 2*(k+1) ≤ n) :
    value (n-k) + Real.log n + 1 ≤ 2*(k+1)/n := by
  have hp : 0 < n := by linarith
  have hm : 1 < n-k := by linarith
  have ht : 0 < n-k := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (complement_pos hm)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n-k-1 by linarith)
  have h₃ := Real.log_le_sub_one_of_pos (div_pos hp ht)
  rw [Real.log_div hp.ne' ht.ne'] at h₃
  calc
    _ ≤ (n/(n-k)-1) + (n-k-1)*(1-1/(n-k)-1) + 1 := by unfold value;linarith
    _ = (k+1)/(n-k) := by field_simp;ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ ht hp]
      nlinarith [mul_nonneg hk (show 0 ≤ n-2*k by linarith)]

end

end ReceiverTest.Isolate
