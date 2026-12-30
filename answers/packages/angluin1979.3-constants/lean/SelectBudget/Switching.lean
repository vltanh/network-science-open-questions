module

public import SelectBudget.Defs

@[expose] public section
open Finset
open Real
open scoped Classical
noncomputable section

namespace SelectBudget


/-- A weighted injection compares admissible SELECT continuations. See `lem:transfer`. -/
theorem transfer {X I : Type} (A B : Finset X) (σ : X → X) (w : X → ℝ)
    (L : X → Finset I) (d : X → I → ℝ) (a : ℝ)
    (hw : ∀ x ∈ B, 0 ≤ w x) (hi : Set.InjOn σ A) (hm : ∀ x ∈ A, σ x ∈ B)
    (hd : ∀ x ∈ A, ∀ i ∈ L x, 0 < d x i)
    (ha : ∀ x ∈ A, ∑ i ∈ L x, 1 / d x i ≤ a)
    (hc : ∀ x ∈ A, w x * (∏ i ∈ L x, d x i) ≤
      w (σ x) * ∏ i ∈ L x, (d x i + 1)) :
    ∑ x ∈ A, w x ≤ exp a * ∑ x ∈ B, w x := by
  have sub : A.image σ ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hm x hx
  calc
    _ ≤ ∑ x ∈ A, exp a * w (σ x) := by
      apply sum_le_sum
      intro x hx
      have dpos := hd x hx
      have hprod : 0 < ∏ i ∈ L x, d x i := prod_pos dpos
      have hfac : (∏ i ∈ L x, (d x i + 1)) / (∏ i ∈ L x, d x i) ≤ exp a := by
        rw [← prod_div_distrib]
        refine le_trans ?_ (exp_le_exp.mpr (ha x hx))
        rw [exp_sum]
        refine Finset.prod_le_prod₀ ?_ ?_
        · exact fun i hi => div_nonneg (by linarith [dpos i hi]) (dpos i hi).le
        · intro i hi
          rw [add_div, div_self (dpos i hi).ne', add_comm]
          exact add_one_le_exp _
      rw [mul_comm (exp a)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hfac (hw _ (hm x hx)))
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hprod).mpr (hc x hx)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← sum_image hi]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => hw i hi) (exp_pos _).le

end SelectBudget
