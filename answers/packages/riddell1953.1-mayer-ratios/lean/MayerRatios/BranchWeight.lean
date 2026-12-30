module

public import MayerRatios.BranchCodes

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

/-- The two-edge star retains the full sibling interaction. -/
lemma star_integral (hf : Repulsive f) (hι : Fintype.card ι = 2) :
    (rootStar ι).integralWeight f = starMass f := by
  let e := Fintype.equivFinOfCardEq hι
  have h : relabel e (rootStar ι) = rootStar (Fin 2) := by
    apply parent_injective
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [parent_relabel]
    rfl
  rw [← integral_relabel hf e, h, starMass, rooted_two hf]
  ring

/-- Dropping only the factors crossing a cut separates the integrals. -/
lemma graft_integral (hf : Repulsive f) (U : Finset ι)
    (a : Tree (Branch U)) (b : Tree (Trunk U)) (v : Option (Trunk U)) :
    (glue U a b v).integralWeight f ≤ a.integralWeight f * b.integralWeight f := by
  rw [← separate_integral _ _ _ hf]
  exact integral_mono ((glue U a b v).weight_int hf) (separate_int _ _ _ hf)
    (weight_le _ _ _ _ hf)

lemma stem_bound (hf : Repulsive f) (p : Single ι) :
    (stemTree p).integralWeight f ≤ stemCost f p :=
  (graft_integral hf _ _ _ _).trans (mul_le_of_le_one_right
    (p.2.1.1.integral_range hf).1 ((rootStar _).integral_range hf).2)

lemma right_bound (hf : Repulsive f) (p : Right ι) :
    (rightTree p).integralWeight f ≤ rightCost f p := by
  apply (graft_integral hf _ _ _ _).trans
  rw [star_integral hf p.2.2.property.2]
  exact le_rfl

lemma double_bound (hf : Repulsive f) (p : Double ι) :
    (doubleTree p).integralWeight f ≤ doubleCost f p :=
  (graft_integral hf _ _ _ _).trans (mul_le_mul_of_nonneg_left (right_bound hf _)
    (p.2.1.1.integral_range hf).1)

lemma arm_bound (hf : Repulsive f) (p : Arms ι) :
    (unfoldArms p).1.integralWeight f ≤ armCost f p := by
  rcases p with p | p | p
  · exact stem_bound hf p
  · exact stem_bound hf p
  · exact double_bound hf p

lemma plan_bound (hf : Repulsive f) (p : Plan ι) :
    (reconstruct p).1.integralWeight f ≤ planCost f p :=
  (graft_integral hf _ _ _ _).trans (mul_le_mul_of_nonneg_right (arm_bound hf _)
    (p.2.2.1.integral_range hf).1)

end
end MayerRatios.Fork
