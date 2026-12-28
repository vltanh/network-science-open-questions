module

public import MarkovRiffle.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

/-- The decrease of energy at a partially revealed transposition. See `lem:gate`. -/
theorem gate (p u v : ℝ) :
    (p * u + (1 - p) * v) ^ 2 + (p * v + (1 - p) * u) ^ 2 =
      u ^ 2 + v ^ 2 - 2 * p * (1 - p) * (u - v) ^ 2 := by
  ring

/-- A stable split thins the aligned cyclic interval with one prescribed color on each side of the seam. See `lem:selected`. -/
theorem selected (b : ℕ → Bool) (i j k : ℕ) (hne : i ≠ j)
    (ha : i < j ↔ b i = b j) :
    arc (before b) i j k ↔ arc (· < ·) i j k ∧ (i ≤ k ↔ b k = b i) := by
  have := lt_or_gt_of_ne hne
  unfold arc before
  cases h₁ : b i <;> cases h₂ : b j <;> cases h₃ : b k <;>
    simp_all <;> split_ifs <;> omega

/-- A uniform row bound for the absolute second-moment matrix controls every linear statistic. See `lem:covariance`. -/
theorem covariance {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : Law Ω)
    (Z : Ω → ι → ℝ) (x : ι → ℝ) (K : ℝ)
    (h : ∀ i, ∑ j, |P.avg (fun ω => Z ω i * Z ω j)| ≤ K) :
    P.avg (fun ω => (∑ i, x i * Z ω i) ^ 2) ≤ K * ∑ i, x i ^ 2 := by
  let c (i j : ι) := P.avg (fun ω => Z ω i * Z ω j)
  let a (i j : ι) := x i ^ 2 * |c i j|
  have hsum : ∑ i, ∑ j, a i j ≤ K * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold a
    rw [← mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have sym (i j : ι) : c j i = c i j := by
    unfold c
    simp_rw [mul_comm (Z _ j)]
  have hpair (i j : ι) : x i * x j * c i j ≤ (a i j + a j i) / 2 := by
    unfold a
    rw [sym i j]
    calc
      _ ≤ |x i * x j * c i j| := le_abs_self _
      _ = |x i| * |x j| * |c i j| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by
        have b := mul_nonneg (sq_nonneg (|x i| - |x j|)) (abs_nonneg (c i j))
        rw [sub_sq, sq_abs, sq_abs] at b
        linarith
  calc
    _ = ∑ i, ∑ j, x i * x j * c i j := by
      unfold c Law.avg
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ i, ∑ j, (a i j + a j i) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      have he : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := sum_comm
      rw [he]
      linarith

end MarkovRiffle
