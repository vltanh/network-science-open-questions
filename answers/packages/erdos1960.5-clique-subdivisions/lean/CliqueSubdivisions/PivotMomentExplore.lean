module

public import CliqueSubdivisions.PivotMomentChain

@[expose] public section

namespace CliqueSubdivisions.Pivot.Moment

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms

variable {Ω I : Type} [DecidableEq I] [Fintype I] {τ : I → I} {i j : I}
    {H : Finset Ω} {R B : Finset I} {P : Ω → I → I} {A : ℝ}

lemma stop_bounds (he : τ j = j) :
    (∑ ω ∈ child P H i j, extent (P ω) τ i) ≤ (child P H i j).card * (1:ℝ) ∧
    (∑ ω ∈ child P H i j, extent (P ω) τ i ^ 2) ≤ (child P H i j).card * (1:ℝ) := by
  have hs (ω) (hω : ω ∈ child P H i j) : extent (P ω) τ i ≤ 1 :=
    stop (by rw [(child_iff.mp hω).2]; exact he)
  constructor
  · refine (sum_le_sum hs).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  refine (sum_le_sum fun ω hω => pow_le_pow_left₀ (extent_nonneg _ _ _) (hs ω hω) 2).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,one_pow]

lemma continue_bounds
    (hm : (∑ ω ∈ child P H i j, extent (P ω) τ (τ j)) ≤ (child P H i j).card * A)
    (hq : (∑ ω ∈ child P H i j, extent (P ω) τ (τ j) ^ 2) ≤ (child P H i j).card * (2*A^2)) :
    (∑ ω ∈ child P H i j, extent (P ω) τ i) ≤ (child P H i j).card * (1 + A) ∧
    (∑ ω ∈ child P H i j, extent (P ω) τ i ^ 2) ≤
      (child P H i j).card * (1 + (2*A + 2*A^2)) := by
  have hs (ω) (hω : ω ∈ child P H i j) : extent (P ω) τ i ≤ 1 + extent (P ω) τ (τ j) := by
    simpa only [(child_iff.mp hω).2] using step (P ω) τ i
  constructor
  · refine (sum_le_sum hs).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
    exact add_le_add le_rfl hm
  have hq' (ω) (hω : ω ∈ child P H i j) :
      extent (P ω) τ i ^ 2 ≤ 1 + 2 * extent (P ω) τ (τ j) + extent (P ω) τ (τ j) ^ 2 :=
    (pow_le_pow_left₀ (extent_nonneg _ _ _) (hs ω hω) 2).trans_eq (by ring)
  refine (sum_le_sum hq').trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [hm,hq]

/-- The conditional chance to stop is at least the reciprocal of A at every exposure. -/
lemma State.moments (h : State P τ H R B i A) (ha : 0 ≤ A) :
    (∑ ω ∈ H, extent (P ω) τ i) ≤ H.card * A ∧
    (∑ ω ∈ H, extent (P ω) τ i ^ 2) ≤ H.card * (2*A^2) := by
  induction R using Finset.strongInductionOn generalizing H i with
  | _ R ih =>
    have hbd (j) (hj : j ∈ R.erase i) :
        (∑ ω ∈ child P H i j, extent (P ω) τ i) ≤
          (child P H i j).card * (1+A-(if j ∈ B then A else 0)) ∧
        (∑ ω ∈ child P H i j, extent (P ω) τ i ^ 2) ≤
          (child P H i j).card * (1+(2*A+2*A^2)-(if j ∈ B then 2*A+2*A^2 else 0)) := by
      by_cases hj' : j ∈ B
      · rw [ite_eq_left hj',ite_eq_left hj',add_sub_cancel_right,add_sub_cancel_right]
        exact stop_bounds ((h.fixed j hj).mpr hj')
      rw [ite_eq_right hj',ite_eq_right hj',sub_zero,sub_zero]
      have hs : rest R i j ⊂ R := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _)
        (erase_ssubset h.here)
      exact (ih _ hs (h.next hj hj')).elim continue_bounds
    constructor
    · exact h.sum_bound _ (fun j hj => (hbd j hj).1) (by linarith only [h.upper])
    exact h.sum_bound _ (fun j hj => (hbd j hj).2) (by
      linarith only [h.upper,mul_le_mul_of_nonneg_left h.upper ha,Nat.cast_nonneg
        (α := ℝ) (R.erase i).card])

end

end CliqueSubdivisions.Pivot.Moment
