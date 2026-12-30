module

public import Cooling.Norm

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Cooling


variable {V : Type} [Fintype V]

/-- Nondecreasing weights allow successive contractions for a varying killed kernel. See `thm:survival`. -/
theorem survival {V : Type} [Fintype V] {A : V → Prop} {w z : V → ℝ}
    {ss : List (Step V)} (g : Growing A w ss z) :
    sq w (alive A ss) ≤ gain ss * (∑ x, z x) := by
  induction g with
  | last h =>
    simp only [sq,mean,alive,gain,one_pow,mul_one,one_mul]
    exact sum_le_sum fun x _ => h x
  | @more w s ss z le bound rest ih =>
    rw [alive,gain,mul_assoc]
    apply le_trans _ ((contraction bound _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)))
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le i) (sq_nonneg _))

lemma atMostOne {K : Kernel V} {f : V → ℝ} (p : ∀ x y, 0 ≤ K x y)
    (r : ∀ x, (∑ y, K x y) ≤ 1) (h : ∀ x, f x ≤ 1) (x : V) :
    act K f x ≤ 1 := by
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (p x y) (h y)).trans (r x)

private lemma limitAlive {A : V → Prop} {w z : V → ℝ}
    {ss : List (Step V)} (g : Growing A w ss z) :
    ∀ x, alive A ss x ≤ 1 := by
  induction g with
  | last h => exact fun _ => le_rfl
  | more _ b _ ih => exact atMostOne b.pos b.rows ih

private lemma outgoing {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) (hf : ∀ x, f x ≤ 1) :
    mean w (fun x => 1 - act K f x) ≤
    mean w (fun x => 1 - ∑ y, K x y) + mean w (fun x => 1 - f x) := by
  have l : flux w K (fun _ y => 1 - f y) ≤ mean w (fun x => 1 - f x) := by
    rw [backwards h]
    exact discard h _ (fun x => sub_nonneg.mpr (hf x))
  apply le_trans _ (add_le_add le_rfl l)
  simp only [mean,act,flux,mul_sub,mul_one,mul_sum,sum_sub_distrib,mul_assoc]
  apply le_of_eq
  ring

/-- Weighted exit probability is at most the accumulated one-step boundary mass. See `thm:obstruction`. -/
theorem obstruction {V : Type} [Fintype V] {A : V → Prop} {w z : V → ℝ}
    {ss : List (Step V)} (g : Growing A w ss z) :
    mean w (fun x => 1 - alive A ss x) ≤ escape A ss := by
  induction g with
  | last h => simp [mean,escape,alive]
  | @more w s ss z le bound rest ih =>
    rw [alive,escape]
    apply le_trans _ ((outgoing bound (alive A ss) (limitAlive rest)).trans
      (add_le_add le_rfl ih))
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le i)
      (sub_nonneg.mpr (atMostOne bound.pos bound.rows (limitAlive rest) i)))

end Cooling
