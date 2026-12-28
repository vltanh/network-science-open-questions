module

public import EdgeMeans.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeMeans

private theorem clipping (x r : ℝ) (hr : 0 < r) :
    |x - clip r x| ≤ x^2/r ∧ |x - clip r x| ≤ |x| := by
  unfold clip
  rcases le_total x (-r) with h|h
  · rw [min_eq_left (by linarith : x ≤ r), max_eq_left h,
      abs_of_nonpos (by linarith : x - -r ≤ 0), abs_of_nonpos (by linarith : x ≤ 0)]
    rw [le_div_iff₀ hr]
    constructor <;> nlinarith [sq_nonneg (x+r), mul_nonpos_of_nonpos_of_nonneg
      (by linarith : x+r ≤ 0) hr.le]
  · rcases le_total x r with hx|hx
    · rw [min_eq_left hx, max_eq_right h, sub_self, abs_zero]
      exact ⟨by positivity, abs_nonneg _⟩
    · rw [min_eq_right hx, max_eq_right (by linarith : -r ≤ r),
        abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (hr.le.trans hx), le_div_iff₀ hr]
      constructor <;> nlinarith [sq_nonneg (x-r), mul_nonneg (sub_nonneg.mpr hx) hr.le]

/-- Estimate the mean lost on clipping, with a separate exceptional event. See `thm:truncation`. -/
theorem truncation {V : Type} [Fintype V] (p x : V → ℝ) (G : Set V)
    (r M : ℝ) (hp : ∀ i, 0 ≤ p i) (hr : 0 < r)
    (hx : ∀ i, i ∉ G → |x i| ≤ M) :
    |avg p x - avg p (fun i => clip r (x i))| ≤
      avg p (kept G (fun i => x i ^ 2)) / r + M * exceptional p G := by
  unfold avg kept exceptional
  rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (hp i)]
  by_cases hi : i ∈ G
  · simp only [hi, ↓reduceIte, mul_zero, add_zero, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (clipping (x i) r hr).1 (hp i)
  · simp only [hi, ↓reduceIte, mul_zero, zero_div, zero_add, mul_comm M]
    exact mul_le_mul_of_nonneg_left ((clipping (x i) r hr).2.trans (hx i hi)) (hp i)

/-- Pass from clipped means to the original limit. See `thm:convergence`. -/
theorem convergence (m e : ℕ → ℝ) (z : ℝ → ℕ → ℝ) (a : ℝ → ℝ) (C b : ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hz : ∀ r > 0, Filter.Tendsto (z r) Filter.atTop (nhds (a r)))
    (ha : Filter.Tendsto a Filter.atTop (nhds b))
    (hm : ∀ r > 0, ∀ n, |m n - z r n| ≤ C/r + e n) :
    Filter.Tendsto m Filter.atTop (nhds b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq : 0 < ε/4 := by linarith
  have ht := (Filter.tendsto_id : Filter.Tendsto (@id ℝ) Filter.atTop Filter.atTop).const_div_atTop C
  obtain ⟨r,hr,h0,h1⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    ((Metric.tendsto_nhds.mp ht _ hq).and (Metric.tendsto_nhds.mp ha _ hq))).exists
  obtain ⟨i,hi⟩ := Metric.tendsto_atTop.mp (hz r hr) _ hq
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp he _ hq
  refine ⟨max i j, fun n hn => ?_⟩
  have h2 := hi n ((le_max_left i j).trans hn)
  have h3 := hj n ((le_max_right i j).trans hn)
  simp only [Real.dist_eq, id_eq, sub_zero] at h0 h1 h2 h3 ⊢
  linarith only [hm r hr n, abs_sub_le (m n) (z r n) b, abs_sub_le (z r n) (a r) b,
    h0, h1, h2, h3, le_abs_self (C/r), le_abs_self (e n)]

end EdgeMeans
