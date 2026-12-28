module

public import PriceSample.Series

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {p : ℝ} {x : ℕ → ℝ} {d j : ℕ}

private def carry (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j i : ℕ) : ℝ :=
  (i : ℝ)*weight (1-p) (j+1+d) i*x (j+i) -
  (i : ℝ)*weight (1-p) (j+1+d) i*x (j+1+i) +
  (j+1 : ℝ)*(weight (1-p) (j+1+d) i*x (j+i) - weight (1-p) (j+d) i*x (j+i))

private lemma carry_sum (hp : 0 < p) (hp' : p < 1)
    (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (d j : ℕ) :
    HasSum (fun i => carry d p x j i - carry d p x j (i+1)) 0 := by
  have h (k : ℕ) := bounded_product (fun i => mul_nonneg (Nat.cast_nonneg i)
    (weight_pos (sub_pos.mpr hp') (j+1+d) i).le) (moment_sum hp hp' (j+1+d)) hx k
  have hs : Summable (carry d p x j) :=
    ((h j).sub (h (j+1))).add (((scaled_sum hp hp' hx (j+1+d) j).sub
      (scaled_sum hp hp' hx (j+d) j)).mul_left (j+1 : ℝ))
  have hh := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have hi := hs.hasSum.sub hh
  simpa only [Finset.sum_range_one, carry, weight, Nat.choose_zero_right, pow_zero,
    Nat.cast_one, Nat.cast_zero, zero_mul, sub_self, mul_zero, zero_add, sub_zero] using hi

private lemma carry_step (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j i : ℕ) :
    carry d p x j (i+1) =
      (1-p)*weight (1-p) (j+1+d) i *
        ((j+1+j+2+d+i)*x (j+1+i) - (j+2+d+i)*x (j+2+i)) := by
  have h := weight_diff (1-p) (j+d) i
  rw [show j+d+1 = j+1+d by omega] at h
  unfold carry
  rw [Nat.cast_add, Nat.cast_one, step, show j+(i+1) = j+1+i by omega,
    show j+1+(i+1) = j+2+i by omega]
  push_cast
  linear_combination (j+1:ℝ) * x (j+1+i) * h

/-- A binomial transform gives the discrepancy from the proposed local parameter. See `lem:residual`. -/
theorem residual (d : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : ℝ)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    HasSum (fun i => weight (1-p) (j+1+d) i * errorTerm d p b x (j+i))
      ((j+1 : ℝ)*raw d p x j - p*(j+1+b)*raw d p x (j+1)) := by
  have h := ((scaled_sum hp hp' hx (j+d) j).hasSum.mul_left (j+1:ℝ)).sub
    ((scaled_sum hp hp' hx (j+1+d) (j+1)).hasSum.mul_left (p*(j+1+b)))
  have z := h.add (carry_sum hp hp' hx d j)
  rw [add_zero] at z
  refine z.congr_fun fun i => ?_
  rw [carry_step, carry, errorTerm, show j+i+1 = j+1+i by omega,
    show j+i+2 = j+2+i by omega]
  push_cast
  ring

/-- The fitted parameter differs from the candidate by a positive factor times the residual. -/
def score (d : ℕ) (p b : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  (j+1 : ℝ)*raw d p x j - p*(j+1+b)*raw d p x (j+1)

lemma score_eq (hp : 0 < p) (hp' : p < 1) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C)
    (hj : 0 < x (j+1)) (d : ℕ) (b : ℝ) :
    score d p b x j = p * raw d p x (j+1) * (fit (sample d p x) j - b) := by
  have hr := raw_pos hp hp' hx hj d
  unfold score fit sample
  rw [show j+1+d = j+d+1 by omega, pow_succ]
  field_simp
  ring

lemma moment_first (d : ℕ) (hp : 0 < p) (hp' : p < 1) (b : ℝ)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    HasSum (fun i : ℕ => (i:ℝ) * (weight (1-p) (j+1+d) i * errorTerm d p b x (j+i)))
      ((1-p)*(j+2+d)*score d p b x (j+1)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((residual d hp hp' b x hx (j+1)).mul_left ((1-p)*(j+2+d))).congr_fun fun i => ?_
  rw [← mul_assoc, Nat.cast_add, Nat.cast_one, weight_next, show j+(i+1) = j+1+i by omega,
    show j+1+d+1 = j+1+1+d by omega]
  push_cast
  ring

lemma moment_second (d : ℕ) (hp : 0 < p) (hp' : p < 1) (b : ℝ)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    HasSum (fun i : ℕ => (i:ℝ)*(i-1) * (weight (1-p) (j+1+d) i * errorTerm d p b x (j+i)))
      ((1-p)*(j+2+d)*((1-p)*(j+3+d)*score d p b x (j+2))) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (moment_first d hp hp' b x hx (j+1)).mul_left ((1-p)*(j+2+d))
  push_cast at h
  rw [show (j:ℝ)+1+2+d = j+3+d by ring] at h
  refine h.congr_fun fun i => ?_
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_comm ((i:ℝ)+1), mul_assoc,
    ← mul_assoc ((i:ℝ)+1) _ _, weight_next, show j+(i+1) = j+1+i by omega,
    show j+1+d+1 = j+1+1+d by omega]
  push_cast
  ring

end PriceSample
