module

public import MayerRatios.ScreenNear

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Negative

variable {d : ℕ} {f : Space d → ℝ} {x : ℝ}

lemma lower_plain (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x)
    (hr : x < (growth f)⁻¹) :
    Summable (fun n => plain f n * x^n) ∧ 0 ≤ stepSeries (plain f) x := by
  have h : growth f * x < 1 := by
    rw [inv_eq_one_div,lt_div_iff₀ (by exact Real.exp_pos _),mul_comm] at hr
    exact hr
  have hx' : ‖growth f * x‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 < growth f from Real.exp_pos _).le hx)]
    exact h
  have hs : Summable (fun n : ℕ => (n+1:ℝ)*(growth f*x)^n) := by
    simpa [add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hx').add (summable_geometric_of_norm_lt_one hx')
  have hn (n : ℕ) := mul_nonneg (plain_nonneg hf n) (pow_nonneg hx n)
  refine ⟨Summable.of_nonneg_of_le hn (fun n => ?_) hs,tsum_nonneg hn⟩
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Cycle.log_bound hf n).1.trans
    (mul_le_mul_of_nonneg_left ((growthBounds hd hf).2.2.1 n).2 (by positivity))) (pow_nonneg hx _)

lemma rooted_has (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    Summable (fun n => rooted f n * x^n) ∧ 0 < stepSeries (rooted f) x :=
  series_sum (Real.exp_pos _) (growthBounds hd hf).2.2.1 hx hr

lemma series_rate {u v : ℕ → ℝ} (hd : 0 < d) (hf : Repulsive f)
    (hrate : LogRates u v) (cap : ∀ n, 0 ≤ u n ∧ u n ≤ rooted f n)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) (hv : Summable fun n => v n * x^n) :
    HasDerivAt (stepSeries u) (stepSeries v x * stepSeries u x) x := by
  have hu := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (cap n).1 (pow_nonneg hx n))
    (fun n => mul_le_mul_of_nonneg_right (cap n).2 (pow_nonneg hx n))
    (rooted_has hd hf hx hr).1
  obtain ⟨a,ha,he⟩ := bounded_series_derivative (g := growth f) (Real.exp_pos _)
    (fun n => ⟨(cap n).1,(cap n).2.trans ((growthBounds hd hf).2.2.1 n).2⟩) hx hr hu
  have he' := cauchy (x := x) hv.hasSum hu.hasSum
  rw [he.unique (he'.congr_fun fun n => by rw [hrate n])] at ha
  exact ha

lemma rooted_deriv (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    HasDerivAt (stepSeries (rooted f))
      (stepSeries (plain f) x * stepSeries (rooted f) x) x :=
  series_rate hd hf (plain_rates hf)
    (fun n => ⟨zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1,le_rfl⟩)
    hx hr (lower_plain hd hf hx hr).1

def Short (f : Space d → ℝ) :=
  ∀ b n, 0 ≤ escape f b n ∧
    escape f b n + Test.rate f (shifted f b) n ≤ plain f n

lemma escape_has (hd : 0 < d) (hf : Repulsive f) (hs : Short f) (b : Space d)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    Summable (fun n => escape f b n * x^n) ∧ 0 ≤ stepSeries (escape f b) x := by
  have hn (n : ℕ) := mul_nonneg (hs b n).1 (pow_nonneg hx n)
  refine ⟨Summable.of_nonneg_of_le hn (fun n => ?_) (lower_plain hd hf hx hr).1,tsum_nonneg hn⟩
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (Test.rate_nonneg hf (shift_gate hf b) n)).trans (hs b n).2)
    (pow_nonneg hx n)

lemma escape_local (hd : 0 < d) (hf : Repulsive f) (hs : Short f) (b : Space d)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    stepSeries (escape f b) x * (overlap f b * (x * stepSeries (rooted f) x)) ≤
      stepSeries (plain f) x := by
  have hu := (rooted_has hd hf hx hr).1.hasSum
  have hl := (lower_plain hd hf hx hr).1
  have he := (escape_has hd hf hs b hx hr).1
  let z := fun i => overlap f b * forward (rooted f) i
  have hz : HasSum (fun i => z i * x^i) (overlap f b * (x * stepSeries (rooted f) x)) :=
    ((Negative.shift (x := x) hu).mul_left (overlap f b)).congr_fun fun i => by
      rw [←mul_assoc]
  have hez := cauchy (x := x) he.hasSum hz
  apply hasSum_le _ hez hl.hasSum
  intro n
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (screen_bound hd hf b (fun i => (hs b i).2) n))
    (pow_nonneg hx n)
  unfold convolution
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hs b i).1
  cases n-i with
  | zero =>
    obtain ⟨_,_,_,hw⟩ := gateRenewal hf (shift_gate hf b)
    simp [z,forward,hw.1]
  | succ m => simpa [z,forward] using test_lower hd hf b m

end
end MayerRatios.Away
