module

public import MayerRatios.ShoreSceneArrival

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

/-- Derivative of the activity factor, indexed by the number of labels before differentiation. -/
def speed (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => scale t n

lemma scale_derivative (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => scale s n) (speed t n) t := by
  have h := (hasDerivAt_pow n t).div_const (n.factorial:ℝ)
  unfold scale
  convert h using 1
  cases n with
  | zero => simp [speed]
  | succ n =>
    simp only [speed, scale, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n:ℝ)+1 ≠ 0 := Nat.cast_add_one_ne_zero _
    field_simp

lemma scale_summable (z K M : ℝ) : Summable (fun n => scale z n * (K^n * M)) := by
  refine ((Real.summable_pow_div_factorial (z*K)).mul_right M).congr fun n => ?_
  rw [scale, mul_pow]
  ring

lemma speed_summable (z K M : ℝ) : Summable (fun n => speed z n * (K^n * M)) := by
  apply (summable_nat_add_iff 1).mp
  refine (scale_summable z K (K*M)).congr fun n => ?_
  rw [speed, pow_succ, mul_assoc (K^n)]

variable {d : ℕ} {f h : Space d → ℝ} {M t z : ℝ} {U : Scene d → ℝ}

lemma scale_le (ht : t ∈ Set.Icc 0 z) (n : ℕ) : scale t n ≤ scale z n :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)

lemma speed_le (ht : t ∈ Set.Icc 0 z) (n : ℕ) : 0 ≤ speed t n ∧ speed t n ≤ speed z n := by
  cases n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n => exact ⟨scale_nonneg ht.1 n,scale_le ht n⟩

lemma scaled_bound (hf : Repulsive f) (hh : Field h) (hm : 0 < M)
    (hb : ∀ Y, |U Y| ≤ M)
    (ht : t ∈ Set.Icc 0 z) (n : ℕ) :
    ‖scale t n * slice f h n U‖ ≤ scale z n * ((∫ x, h x)^n * M) := by
  rw [norm_mul, Real.norm_of_nonneg (scale_nonneg ht.1 n), Real.norm_eq_abs]
  have hn : 0 ≤ ∫ x, h x := integral_nonneg hh.nonneg
  exact (mul_le_mul_of_nonneg_left (slice_bound hf hh hb n) (scale_nonneg ht.1 n)).trans
    (mul_le_mul_of_nonneg_right (scale_le ht n) (by positivity))

lemma speed_bound (hf : Repulsive f) (hh : Field h) (hz : 0 < z) (hb : ∀ Y, |U Y| ≤ M)
    (ht : t ∈ Set.Icc 0 z) (n : ℕ) :
    ‖speed t n * slice f h n U‖ ≤ speed z n * ((∫ x, h x)^n * M) := by
  obtain ⟨h₁,h₂⟩ := speed_le ht n
  rw [norm_mul, Real.norm_of_nonneg h₁, Real.norm_eq_abs]
  exact mul_le_mul h₂ (slice_bound hf hh hb n) (abs_nonneg _) (speed_le (Set.right_mem_Icc.mpr hz.le) n).1

lemma speed_series (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t)
    (hu : Measurable U) (hb : ∀ Y, |U Y| ≤ M) :
    HasSum (fun n => speed t n * slice f h n U)
      (∫ Y, arrival f h U Y ∂ensemble f h t) := by
  have hi := observable_int hf hh ht (arrival_measurable hf hh hu) (arrival_bound hf hh hb)
  apply (hasSum_nat_add_iff' 1).mp
  rw [sum_range_one, speed, zero_mul, sub_zero]
  refine (slice_series hf hh ht hi).congr_fun fun n => ?_
  rw [speed, slice_arrival hf hh hu hb]

end
end MayerRatios.Shore.Process
