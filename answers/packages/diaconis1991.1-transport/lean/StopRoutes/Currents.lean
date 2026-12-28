module

public import StopRoutes.Rows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

lemma opposite (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total a b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

/-- Directed gradient currents, `thm:gradient`. -/
theorem gradient {X : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (Q : X → X → ℝ) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) :
    (∀ i x y, 0 ≤ current Q Z i x y) ∧
    (∀ i x, (∑ y, (current Q Z i x y - current Q Z i y x)) = p x * (Point x i - p i)) ∧
    ∀ x y, (∑ i, current Q Z i x y) = Q x y * halfDist Z x y := by
  refine ⟨fun i x y => ?_, fun i x => ?_, fun x y => ?_⟩
  · rw [current, hq]
    exact mul_nonneg (mul_nonneg (h.prob.1 x) ((h.rows x).1 y)) (le_max_right _ _)
  · have step (y : X) : current Q Z i x y - current Q Z i y x =
        p x * (P x y * Z x i - P x y * Z y i) := by
      rw [current, current, hs y x, ← mul_sub, opposite, hq]
      ring
    simp only [step, ← mul_sum, sum_sub_distrib, ← sum_mul, (h.rows x).2, one_mul, h.inv]
  · simp only [current, ← mul_sum, positiveMass Z hc]

lemma divergence {X : Type} [Fintype X] (J : X → X → ℝ) (f : X → ℝ) :
    (∑ x, ∑ y, J x y * (f y - f x)) = -∑ x, (∑ y, (J x y - J y x)) * f x := by
  simp only [mul_sub, sum_sub_distrib, sub_mul, sum_mul]
  rw [sum_comm (f := fun x y => J x y * f y)]
  ring

/-- First moments through edge loads, `thm:first`. -/
theorem firstMoment {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d) :
    mean p d ≤ ∑ x, ∑ y, Q x y * halfDist Z x y * d x y := by
  obtain ⟨hn, bal, load⟩ := gradient p P Z Q h hq hs hc
  have row (i : X) :
      (∑ x, p i * p x * d i x) ≤ ∑ x, ∑ y, current Q Z i x y * d x y := by
    calc
      _ = ∑ x, ∑ y, current Q Z i x y * (d i y - d i x) := by
        rw [divergence (current Q Z i) (d i)]
        simp only [bal, ← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases hxi : x = i
        · simp [hxi, hd.self]
        · rw [Point, ite_eq_right hxi]
          ring
      _ ≤ _ := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (by linarith [hd.tri i x y]) (hn i x y)
  refine (sum_le_sum (s := univ) fun i _ => row i).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, load]

end StopRoutes
