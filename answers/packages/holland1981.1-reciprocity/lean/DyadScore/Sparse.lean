module

public import DyadScore.Types

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- The diagonal correction in the fitted product of degree margins. See `lem:margin`. -/
theorem marginProxy {V : Type} [Fintype V] (u v : V → ℝ) (m : ℝ) :
    let x := fun i j => u i * v j / m
    (∑ i, ∑ j, if i = j then 0 else x i j * x j i) =
      ((∑ i, u i * v i)/m)^2 - ∑ i, (u i*v i/m)^2 := by
  let f (i : V) := u i * v i / m
  have h : (∑ i, u i * v i)/m = ∑ i, f i := by
    simp only [f, div_eq_mul_inv, sum_mul]
  dsimp
  rw [h, sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  have he : (u i * v i / m)^2 = ∑ j, if i = j then f i * f j else 0 := by
    simp [f, sq]
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h' : i = j
  · simp [h']
  · simp only [ite_eq_right h', sub_zero, f]
    ring

/-- Equal totals remove the fixed point normalization. See `lem:balance`. -/
theorem fixedMargins {V : Type} [Fintype V] (u v : V → ℝ) (x : V → V → ℝ)
    (k : ℝ) (hm : ∑ i, u i = ∑ j, v j) (hp : 0 < ∑ i, u i)
    (hr : ∀ i, ∑ j, x i j = u i) (hc : ∀ j, ∑ i, x i j = k * v j) :
    k = 1 := by
  have h : (∑ i, u i) = k * ∑ i, u i := by
    conv => lhs; rw [← show (∑ i, ∑ j, x i j) = ∑ i, u i from sum_congr rfl fun i _ => hr i]
    rw [sum_comm, hm, mul_sum]
    exact sum_congr rfl fun i _ => hc i
  apply mul_right_cancel₀ hp.ne'
  rw [one_mul, ← h]

/-- Positive counts give a finite Poisson maximizer. See `lem:poisson`. -/
theorem poisson (m a b : ℝ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    gain m a b ≤ gain m a (m/a) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < b/(m/a) from by positivity)
  rw [Real.log_div hb.ne' (by positivity)] at h
  have hl := mul_le_mul_of_nonneg_left h hm.le
  have he : m * (b / (m / a) - 1) = a*b - m := by
    field_simp
  rw [he] at hl
  have ht : a * (m / a) = m := by field_simp
  unfold gain
  linarith

/-- The zero count gives the limiting value at the boundary. See `lem:zero`. -/
theorem zeroCount (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain 0 a b = a - a*b ∧ gain 0 a b ≤ a := by
  unfold gain
  constructor
  · ring
  · nlinarith [mul_nonneg ha hb]

end DyadScore
