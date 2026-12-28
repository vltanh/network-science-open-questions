module

public import EdgeMeans.Defs
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeMeans

/-- Propagate an approximation through one raw power. See `lem:power`. -/
theorem power (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) (j : ℕ) :
    |x^(j+1)-y^(j+1)| ≤ ((j:ℝ)+1)*M^j*|x-y| := by
  have hm := (abs_nonneg _).trans hx
  induction j with
  | zero => simp
  | succ k ih =>
    calc
      _ = |x * (x^(k+1) - y^(k+1)) + y^(k+1)*(x-y)| := by congr 1; ring
      _ ≤ |x * (x^(k+1) - y^(k+1))| + |y^(k+1)*(x-y)| := abs_add_le _ _
      _ ≤ M * (((k:ℝ)+1)*M^k*|x-y|) + M^(k+1)*|x-y| := by
          rw [abs_mul, abs_mul, abs_pow]
          exact add_le_add (mul_le_mul hx ih (abs_nonneg _) hm)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))
      _ = _ := by push_cast; ring

/-- Control a centered moment from errors in raw moments. See `thm:translate`. -/
theorem translate (s t : ℕ → ℝ) (b e : ℝ) (k : ℕ)
    (h : ∀ i ≤ k, |s i - t i| ≤ e) :
    |centered s b k - centered t b k| ≤ e*(1+|b|)^k := by
  unfold centered
  rw [← sum_sub_distrib, add_pow, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast,
    one_pow, one_mul, ← mul_assoc e]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity))
    (by positivity)

/-- Transfer a nonnegative statistic through weighted incidence counts. See `thm:surgery`. -/
theorem surgery {V W : Type} [Fintype V] [Fintype W]
    (w : V → W → ℝ) (x : V → ℝ) (y : W → ℝ) (a b : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (ha : ∀ i, a ≤ ∑ j, w i j) (hb : ∀ j, ∑ i, w i j ≤ b)
    (hc : ∀ i j, 0 < w i j → x i ≤ y j) :
    a * (∑ i, x i) ≤ b * (∑ j, y j) := by
  calc
    _ ≤ ∑ i, ∑ j, w i j * x i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ha i) (hx i)
    _ ≤ ∑ i, ∑ j, w i j * y j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases (hw i j).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hc i j h) h.le
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun j _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hb j) (hy j)

/-- Pay one second moment for a density change. See `thm:likelihood`. -/
theorem likelihood {V : Type} [Fintype V] (p L x : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (avg p (fun i => L i * x i))^2 ≤
      avg p (fun i => L i ^ 2) * avg p (fun i => x i ^ 2) := by
  let f i := Real.sqrt (p i) * L i
  let g i := Real.sqrt (p i) * x i
  have h0 i : f i * g i = p i * (L i * x i) := by
    unfold f g
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i)]
  have h1 i : f i ^ 2 = p i * L i ^ 2 := by
    unfold f
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have h2 i : g i ^ 2 = p i * x i ^ 2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (hp i)]
  simpa only [avg, h0, h1, h2] using sum_mul_sq_le_sq_mul_sq univ f g

end EdgeMeans
