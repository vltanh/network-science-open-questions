module

public import PerfectMark.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PerfectMark



/-- Multiplicity controls both a spectral maximum and a fourth moment. See `lem:rep`. -/
theorem repeated {I : Type} [Fintype I] (d z : I → ℝ) (b m : ℝ)
    (h : 0 < b) (hb : ∀ i, b ≤ d i) (hd : ∀ i, 0 ≤ d i)
    (hs : (∑ i, d i * (z i)^2) ≤ m) (j : I) :
    b * z j ^ 2 ≤ m ∧ (∑ i, d i * (z i)^4) ≤ m * m / b := by
  have ht (i : I) : b * z i ^ 2 ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)) ?_
    exact le_trans (single_le_sum (f := fun i => d i * z i^2)
      (fun k _ => mul_nonneg (hd k) (sq_nonneg _)) (mem_univ i)) hs
  have hm : 0 ≤ m := le_trans (mul_nonneg h.le (sq_nonneg _)) (ht j)
  refine ⟨ht j, (le_div_iff₀ h).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hm)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  calc
    _ = d i * z i ^ 2 * (b * z i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht i) (mul_nonneg (hd i) (sq_nonneg _))

/-- Duplicating an input removes its complementary bounded factor. See `lem:dup`. -/
theorem duplicate {I J : Type} [Fintype I] [Fintype J]
    (f : I → J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hu : ∑ j, y j = 1) (v : J → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    (∑ j, y j * v j * ∑ i, x i * f i j)^2 ≤
      ∑ i, ∑ k, x i * x k * |∑ j, y j * f i j * f k j| := by
  let g (j : J) := ∑ i, x i * f i j
  have H := sum_mul_sq_le_sq_mul_sq univ
    (fun j => Real.sqrt (y j) * v j) (fun j => Real.sqrt (y j) * g j)
  have A : ∑ j, (Real.sqrt (y j) * v j)^2 ≤ 1 := by
    refine le_trans (b := ∑ j, y j) (sum_le_sum fun j _ => ?_) hu.le
    rw [mul_pow,Real.sq_sqrt (hy j)]
    apply mul_le_of_le_one_right (hy j)
    nlinarith [sq_abs (v j),abs_nonneg (v j),hv j]
  have E (j : J) : Real.sqrt (y j) * v j * (Real.sqrt (y j) * g j) =
      y j * v j * g j := by
    rw [show Real.sqrt (y j) * v j * (Real.sqrt (y j) * g j) =
      Real.sqrt (y j)^2 * v j * g j by ring, Real.sq_sqrt (hy j)]
  simp only [E] at H
  refine H.trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sq_nonneg _) A).trans ?_)
  have D (j : J) : (Real.sqrt (y j) * g j)^2 =
      ∑ i, ∑ k, x i * x k * (y j * f i j * f k j) := by
    rw [mul_pow,Real.sq_sqrt (hy j)]
    simp only [g,sq,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  simp only [D]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hx i) (hx k))

/-- The averaged low projection is bounded by a fourth spectral moment. See `lem:proj`. -/
theorem projected {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (F : I → J → ℝ) (P : J → J → ℝ) (m : ℝ)
    (hv : ∀ j, 0 ≤ v j) (hp : ∀ j k, P j k ≤ m) :
    (∑ a, ∑ b, w a * w b * ∑ i, ∑ j, v i * v j * P i j *
      (F a i * F b i) * (F a j * F b j)) ≤
    m * ∑ i, ∑ j, v i * v j * (∑ a, w a * F a i * F a j)^2 := by
  have E (i j : J) : (∑ a, ∑ b, w a * w b * (v i * v j * P i j *
      (F a i * F b i) * (F a j * F b j))) =
      v i * v j * P i j * (∑ a, w a * F a i * F a j)^2 := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [E]
  calc
    _ ≤ v i * v j * m * (∑ a, w a * F a i * F a j)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp i j) (mul_nonneg (hv i) (hv j))) (sq_nonneg _)
    _ = _ := by ring

end PerfectMark
