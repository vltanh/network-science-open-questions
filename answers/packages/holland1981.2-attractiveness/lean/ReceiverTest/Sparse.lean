module

public import ReceiverTest.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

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

/-- Equal totals force proportional columns to match. See `lem:loopless`. -/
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

end ReceiverTest
