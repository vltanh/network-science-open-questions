module

public import StopRoutes.Costs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

lemma reverseCost {X : Type} [Fintype X] (p : X → ℝ) (d : X → X → ℝ)
    (uses : X → X → Prop) (hp : Prob p) (hd : Distance d)
    (hu : ∀ x y, uses x y → ¬uses y x) :
    arcCost p d uses ≤ mean p d / 2 := by
  let k := fun x y => if uses x y then p x * p y * d x y else 0
  have e (x y : X) : k x y + k y x ≤ p x * p y * d x y := by
    have h := mul_nonneg (mul_nonneg (hp.1 x) (hp.1 y)) (hd.nonneg x y)
    by_cases a : uses x y
    · simp [k, a, hu x y a]
    · by_cases b : uses y x
      · simp [k, a, b, hd.symm y x, mul_comm (p y)]
      · simpa [k, a, b] using h
  have b := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => e x y
  simp only [sum_add_distrib] at b
  rw [sum_comm (f := fun x y => k y x)] at b
  change (∑ x, ∑ y, k x y) ≤ (∑ x, ∑ y, p x * p y * d x y) / 2
  linarith

/-- Directed resistance costs, `thm:resistance`. -/
theorem resistance {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ)
    (uses : X → X → Prop) (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (hu : ∀ x y, uses x y → ¬uses y x)
    (hr : ∀ x y, Q x y * d x y ≤ 1) :
    arcCost p d uses ≤
      (∑ x, ∑ y, if x ≠ y ∧ 0 < Q x y then halfDist Z x y else 0) / 2 := by
  refine (reverseCost p d uses h.prob hd hu).trans ?_
  refine div_le_div_of_nonneg_right ((firstMoment p P Z Q d h hq hs hc hd).trans ?_)
    (by positivity)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy, hd.self]
  · have hn : 0 ≤ Q x y := by
      rw [hq]
      exact mul_nonneg (h.prob.1 x) ((h.rows x).1 y)
    rcases hn.eq_or_lt with he|he
    · simp [← he]
    · rw [ite_eq_left (And.intro hxy he)]
      calc
        _ = Q x y * d x y * halfDist Z x y := by ring
        _ ≤ _ := mul_le_of_le_one_left (halfNonneg Z x y) (hr x y)

/-- Length costs through resistance, `thm:length`. -/
theorem lengthCost {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (uses : X → X → Prop) (a b : X) (l : X → X → ℝ) (n : ℝ)
    (hp : Prob p) (ha : 0 < Q a b)
    (hl : ∀ x y, uses x y → l x y ≤ n * (Q a b * d x y)) :
    arcCost p l uses / Q a b ≤ n * arcCost p d uses := by
  rw [div_le_iff₀ ha]
  unfold arcCost
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : uses x y
  · rw [ite_eq_left h, ite_eq_left h]
    calc
      _ ≤ p x * p y * (n * (Q a b * d x y)) :=
        mul_le_mul_of_nonneg_left (hl x y h) (mul_nonneg (hp.1 x) (hp.1 y))
      _ = _ := by ring
  · simp [h]

end StopRoutes
