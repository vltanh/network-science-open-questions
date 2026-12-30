module

public import MayerRatios.NbcWeights

@[expose] public section

namespace MayerRatios

open Finset Nbc
open scoped Classical
noncomputable section

/-- Every increasing tree contributes its entire edge product. -/
theorem increasingBound {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (i : Fin d) (x : ι → Space d) (hx : Function.Injective fun v => pinned x v i) :
    (∑' t : Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) ≤
      (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by
  have hc : Function.Injective (coordinate i x) := hx
  rw [increasing_expectation hf i x,kernel_expectation hc]
  refine sum_le_sum fun H hH => mul_le_mul_of_nonneg_left ?_
    (probability_nonneg (retention_nonneg hf x) (retention_le hf x) _ _)
  exact Nat.cast_le.mpr (eligible_le hc ((allEdges_loopless _).subset (mem_powerset.mp hH)))

/-- Lower-neighbour cliques force equality when the root is the least vertex. -/
theorem increasingEq_of_lowerClique {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}
    (hf : Repulsive f) (i : Fin d) (x : ι → Space d)
    (hx : Function.Injective fun v => pinned x v i) (hroot : ∀ j, 0 < x j i)
    (hclique : ∀ u v w : Option ι, u ≠ v → pinned x u i < pinned x w i →
      pinned x v i < pinned x w i → 0 < f (pinned x u - pinned x w) →
      0 < f (pinned x v - pinned x w) → f (pinned x u - pinned x v) = 1) :
    (∑' t : Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) =
      (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by
  have hc : Function.Injective (coordinate i x) := hx
  have hr : ∀ j, coordinate i x none < coordinate i x (some j) := hroot
  rw [increasing_expectation hf i x,kernel_expectation hc]
  refine sum_congr rfl fun H hH => ?_
  by_cases hz : probability (retention f x) (allEdges (Option ι)) H = 0
  · simp [hz]
  have hp (u v : Option ι) (he : s(u,v) ∈ H) : 0 < f (pinned x u - pinned x v) := by
    rw [← retention_mk hf]
    exact (retention_nonneg hf x _).lt_of_ne (present_nonzero hz he).symm
  have hl : LowerClique (coordinate i x) H := by
    intro u v w hne hu hv eu ev
    refine certain_present hz (allEdges_mem.mpr (mt Sym2.mk_isDiag_iff.mp hne)) ?_
    rw [retention_mk hf]
    exact hclique u v w hne hu hv (hp u w eu) (hp v w ev)
  rw [eligible_eq hc ((allEdges_loopless _).subset (mem_powerset.mp hH)) hr hl]

end
end MayerRatios
