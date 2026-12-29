module

public import FiberBound.AxisTariff
public import FiberBound.AxisYield
public import FiberBound.Merging

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

open Triple

/-- Companion Theorem 26 `thm:rankTwoExact`.
The degree-18 example has unattained invariant threshold 104/19 and finite bound 6. -/
theorem rankTwoExact :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    IsLUB (Virtual.periodic (adjacent A) frame) (104/19) ∧
    IsLUB (bondScores (adjacent A) frame (jumps A)) (104/19) ∧
    104/19 ∉ bondScores (adjacent A) frame (jumps A) := by
  obtain ⟨he,hJ,hnt,hi,hf,_⟩ := rankTwo
  obtain ⟨b,hb,hp,_⟩ := tilingCriterion A₀ (by simp [A₀]) (by decide)
  have heq : (b:ℝ) = 104/19 := by
    refine le_antisymm (hb.2 (fun _ hz => chargeUpper _ hz)) ?_
    apply Rows.to_limit
    intro n hn
    obtain ⟨z,hz,h⟩ := trackLower n hn
    exact h.trans (hp.1 hz)
  rw [heq] at hb hp
  refine ⟨he,hJ,hnt,hi,hf,hp,hb,?_⟩
  intro hm
  let : Countable Words := Virtual.Tree.countable
  let : Infinite Words := Infinite.of_injective _ horiz_inj
  obtain ⟨z,hz,hl⟩ := nonattainment _ _ _ he _ hm
  exact hl.not_ge (hb.1 hz)

end Axis

end FiberBound
