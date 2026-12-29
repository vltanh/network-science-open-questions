module

public import Posterior.Scores

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

/-- Compare channels in conditional supermodular order. See `thm:comparison`. -/
theorem comparison {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ info a q := by
  apply le_trans _ (properScore a p q ha hp hq)
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hd x _ (hs x)) (ha x).le

/-- Allow an additive error in the submodularity condition. See `thm:defect`. -/
theorem defect {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (b : X → Y → ℝ)
    (hs : ∀ x, submodular (fun y ↦ score a p x y - b x y)) :
    info a p - info a q ≤ average a p b - average a q b := by
  have h : average a p (fun x y ↦ score a p x y - b x y) ≤
      average a q (fun x y ↦ score a p x y - b x y) :=
    sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hd x _ (hs x)) (ha x).le
  have k := properScore a p q ha hp hq
  unfold info average at *
  simp only [mul_sub, sum_sub_distrib] at h
  linarith

end Posterior
