module

public import Permeability.Recovery
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open Finset
namespace Permeability

variable {X Ω I H : Type*} [Fintype Ω] [Fintype I] [Fintype H]

theorem adaptive_bound (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hk : ∀ x y, 0 ≤ k x y) (hf : ∀ x y, 0 ≤ f x y)
    (h : ∀ x, ∑ y, k x y * f x y ≤ u) (t : ℕ) (x : X) :
    moment k nextState f t x ≤ u^t := by
  induction t generalizing x with
  | zero => simp [moment]
  | succ t ih =>
    rw [moment, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) (pow_nonneg hu t))
    rw [sum_mul]
    exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (ih _) (mul_nonneg (hk _ _) (hf _ _))

theorem adaptive_mean (k : X → Ω → ℝ) (nextState : X → Ω → X) (f : X → Ω → ℝ)
    (h : ∀ x, ∑ y, k x y * f x y = 1) (t : ℕ) (x : X) :
    moment k nextState f t x = 1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [moment, ih, h]

theorem concentration (P : Ω → ℝ) (W : I → Ω → ℝ)
    {B U V : ℝ} (b : B = Fintype.card I)
    (p : ∑ y, P y = 1) (e : ∀ i, ∑ y, P y * W i y = 1)
    (u : 0 ≤ U)
    (d : ∀ i, ∑ y, P y * (W i y * W i y) ≤ V)
    (o : ∀ i j, i ≠ j → ∑ y, P y * (W i y * W j y) ≤ U) :
    ∑ y, P y * (total W y - B)^2 ≤ B*V + B^2*(U-1) := by
  classical
  have fst : ∑ y, P y * total W y = B := by
    simp only [total, mul_sum]
    rw [sum_comm]
    simp [e, b]
  have bound : ∀ i j, ∑ y, P y * (W i y * W j y) ≤ U + if i = j then V else 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      exact (d i).trans (le_add_of_nonneg_left u)
    · simpa [h] using o i j h
  have snd : ∑ y, P y * (total W y * total W y) ≤ B^2*U + B*V := by
    calc
      _ = ∑ i, ∑ j, ∑ y, P y * (W i y * W j y) := by
        simp only [total, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [mul_comm (W i _)]
      _ ≤ ∑ i, ∑ j, (U + if i = j then V else 0) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ bound i j
      _ = _ := by simp [sum_add_distrib, b]; ring
  calc
    _ = (∑ y, P y * (total W y * total W y)) -
          (∑ y, P y * total W y)*(2*B) + (∑ y, P y)*B^2 := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by rw [p, fst]; linarith

/-- The decoder's mass is small when the average score concentrates and
each alternative dominates its score times the true mass. -/
theorem decision (P : H → Ω → ℝ) (W : H → I → Ω → ℝ) (dec : Ω → H)
    (alt : H → I → H) (inj : ∀ h, Function.Injective (alt h))
    {a B E : ℝ} (ha : 0 < a) (hb : 0 < B)
    (hp : ∀ h y, 0 ≤ P h y) (p : ∀ h, ∑ y, P h y = 1)
    (cost : ∀ h, ∑ y, P h y * (total (W h) y - B)^2 ≤ E)
    (change : ∀ h i y, a * P h y * W h i y ≤ P (alt h i) y) :
    a*B^2 * (∑ y, P (dec y) y) ≤
      (Fintype.card H : ℝ) * (4*a*E + 2*B) := by
  classical
  have point : ∀ y, a*B^2 * P (dec y) y ≤
      ∑ h, (4*a * (P h y * (total (W h) y-B)^2) + 2*B*P h y) := by
    intro y
    let h := dec y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have m : a * P h y * total (W h) y ≤ ∑ k, P k y := by
      unfold total
      rw [mul_sum]
      apply (sum_le_sum (s := univ) (fun i _ ↦ change h i y)).trans
      rw [← sum_image (f := fun k ↦ P k y) (inj h).injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ hp k y
    have nn : 0 ≤ ∑ k, P k y := sum_nonneg fun k _ ↦ hp k y
    have c : P h y * (total (W h) y - B)^2 ≤
        ∑ k, P k y * (total (W k) y - B)^2 :=
      single_le_sum (f := fun k ↦ P k y * (total (W k) y - B)^2)
        (fun k _ ↦ mul_nonneg (hp k y) (sq_nonneg _)) (mem_univ h)
    suffices a*B^2 * P h y ≤ 4*a * (P h y * (total (W h) y-B)^2) +
        2*B*(∑ k, P k y) from
      this.trans (add_le_add_left (mul_le_mul_of_nonneg_left c (by positivity)) _)
    by_cases small : 2 * total (W h) y ≤ B
    · have b' : B^2 ≤ 4*(total (W h) y-B)^2 := by
        nlinarith [sq_nonneg (2*total (W h) y-B), mul_nonneg hb.le (sub_nonneg.mpr small)]
      have r := mul_le_mul_of_nonneg_left b' (mul_nonneg ha.le (hp h y))
      linarith [mul_nonneg hb.le nn]
    · have l := mul_le_mul_of_nonneg_left (le_of_not_ge small)
        (mul_nonneg (mul_nonneg ha.le (hp h y)) hb.le)
      have r := mul_le_mul_of_nonneg_left m hb.le
      have z := mul_nonneg (mul_nonneg ha.le (hp h y)) (sq_nonneg (total (W h) y - B))
      linarith
  rw [mul_sum]
  refine (sum_le_sum (fun y _ ↦ point y)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _h : H, (4*a*E + 2*B) := by
      apply sum_le_sum
      intro h _
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, p, mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (cost h) (by positivity)) _
    _ = _ := by simp

end Permeability
