module

public import BondClusters.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BondClusters

variable {V : Type}

/-- Bernoulli configuration masses sum to one. See `lem:mass`. -/
theorem normalized {E : Type} [Fintype E] (p : ℝ) :
    (∑ w : E → Bool, mass p w) = 1 := by
  simpa [mass] using (Fintype.prod_sum
    (fun (_ : E) (x : Bool) => if x then p else 1-p)).symm

/-- The cumulative join probability is a cut power. See `thm:cut`. -/
theorem cumulative {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    (p : ℝ) (U : E → A) (a : A) :
    (∑ w, if joined U w ≤ a then mass p w else 0) = (1-p)^cuts U a := by
  let f (i : E) (b : Bool) := (if b then p else 1-p) *
    (if (if b then U i else ⊥) ≤ a then (1:ℝ) else 0)
  have hf (i : E) : (∑ b, f i b) = if ¬ U i ≤ a then 1-p else 1 := by
    by_cases hi : U i ≤ a <;> simp [f,hi]
  calc
    _ = ∑ w : E → Bool, ∏ i, f i (w i) := by
      refine sum_congr rfl fun w _ => ?_
      unfold f
      rw [prod_mul_distrib,prod_boole]
      by_cases h : joined U w ≤ a
      · rw [ite_eq_left h, ite_eq_left (Finset.sup_le_iff.mp h), mul_one];rfl
      · rw [ite_eq_right h, ite_eq_right (mt Finset.sup_le_iff.mpr h), mul_zero]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp only [hf,←prod_filter,prod_const,cuts]

/-- Möbius inversion gives the exact join law. See `thm:inversion`. -/
theorem inversion {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    [LocallyFiniteOrder A] (p : ℝ) (U : E → A) (a : A) :
    law p U a = mob p U a := by
  unfold law mob
  simp_rw [←cumulative p U,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have hid : ((Icc (⊥:A) a).filter fun b => joined U w ≤ b) = Icc (joined U w) a := by
    ext x
    simp [and_comm]
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,hid,←sum_mul,IncidenceAlgebra.sum_Icc_mu_left]
  split <;> simp

end BondClusters
