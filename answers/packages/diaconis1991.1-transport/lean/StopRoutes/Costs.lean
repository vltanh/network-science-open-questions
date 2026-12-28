module

public import StopRoutes.Currents

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

lemma contract {X : Type} [Fintype X] {p : X → ℝ} {Q d : X → X → ℝ} {t : ℝ}
    (hq : ∀ x y, 0 ≤ Q x y) (hd : Distance d) (ht : 0 ≤ t)
    (hb : Poincare p Q t) (f : X → ℝ) (hf : ∀ x y, f x ≤ f y + d x y) :
    (∑ x, p x * f x ^ 2) - (∑ x, p x * f x) ^ 2 ≤ t / 2 * energy Q d := by
  refine (hb f).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hq x y)
  apply sq_le_sq' <;> linarith [hf x y, hf y x, hd.symm x y]

/-- Tensorized Poincaré inequality, `thm:tensor`. -/
theorem tensor {X : Type} [Fintype X] (p : X → ℝ) (Q d : X → X → ℝ)
    (t : ℝ) (hp : Prob p) (hq : ∀ x y, 0 ≤ Q x y) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d - (mean p d) ^ 2 ≤ t * energy Q d := by
  let g := fun x => ∑ y, p y * d x y
  have hg : ∀ x y, g x ≤ g y + d x y := by
    intro x y
    calc
      _ ≤ ∑ i, p i * (d y i + d x y) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by linarith [hd.tri x y i]) (hp.1 i)
      _ = _ := by simp only [g, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
  have row (i : X) : (∑ y, p y * d i y ^ 2) - (g i) ^ 2 ≤ t / 2 * energy Q d :=
    contract hq hd ht hb (d i) fun x y => by linarith [hd.tri i y x, hd.symm x y]
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (row i) (hp.1 i)
  simp only [mul_sub, mul_sum, sum_sub_distrib, ← mul_assoc] at a
  have k : (∑ i, p i * (t / 2 * energy Q d)) = t / 2 * energy Q d := by
    rw [← sum_mul, hp.2, one_mul]
  simp only [← mul_assoc] at k
  have b := contract hq hd ht hb g hg
  have e : (∑ x, p x * g x) = mean p d := by simp only [mean, g, mul_sum, mul_assoc]
  rw [e] at b
  unfold second
  linarith

lemma costCS {X : Type} [Fintype X] {Q : X → X → ℝ} (a d : X → X → ℝ)
    (hq : ∀ x y, 0 ≤ Q x y) :
    (∑ x, ∑ y, Q x y * a x y * d x y) ^ 2 ≤ energy Q a * energy Q d := by
  unfold energy
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => sum_nonneg fun y _ => mul_nonneg (hq x y) (sq_nonneg _)
  · exact fun x _ => sum_nonneg fun y _ => mul_nonneg (hq x y) (sq_nonneg _)
  intro x _
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun y _ => mul_nonneg (hq x y) (sq_nonneg _))
    (fun y _ => mul_nonneg (hq x y) (sq_nonneg _)) (fun y _ => ?_)
  exact le_of_eq (by ring)

/-- Metric transport bound, `thm:transport`. -/
theorem transport {X : Type} [Fintype X] (p : X → ℝ)
    (P Z Q d : X → X → ℝ) (t : ℝ)
    (h : Kernel p P Z) (hq : ∀ x y, Q x y = p x * P x y)
    (hs : ∀ x y, Q x y = Q y x) (hc : ∀ x, ∑ i, Z x i = 0) (hd : Distance d)
    (ht : 0 ≤ t) (hb : Poincare p Q t) :
    second p d ≤ (t + energy Q (halfDist Z)) * energy Q d := by
  have hn : ∀ x y, 0 ≤ Q x y := fun x y =>
    (hq x y).symm ▸ mul_nonneg (h.prob.1 x) ((h.rows x).1 y)
  have hp : 0 ≤ mean p d := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (h.prob.1 x) (h.prob.1 y)) (hd.nonneg _ _)
  have f := firstMoment p P Z Q d h hq hs hc hd
  have g := tensor p Q d t h.prob hn hd ht hb
  have k := ((sq_le_sq₀ hp (hp.trans f)).mpr f).trans (costCS (halfDist Z) d hn)
  linarith

lemma halfNonneg {X : Type} [Fintype X] (Z : X → X → ℝ) (x y : X) :
    0 ≤ halfDist Z x y :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

/-- Replacing local costs by upper bounds, `thm:substitute`. -/
theorem substitute {X : Type} [Fintype X] (Q Z a : X → X → ℝ)
    (hq : ∀ x y, 0 ≤ Q x y) (ha : ∀ x y, x ≠ y → halfDist Z x y ≤ a x y) :
    energy Q (halfDist Z) ≤ ∑ x, ∑ y, if x = y then 0 else Q x y * a x y ^ 2 := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : x = y
  · simp [h, halfDist]
  · rw [ite_eq_right h]
    have b := halfNonneg Z x y
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ b (b.trans (ha x y h))).mpr (ha x y h)) (hq x y)

end StopRoutes
