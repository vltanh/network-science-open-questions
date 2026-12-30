module

public import MayerRatios.ProfileDefs
public import MayerRatios.Relabel

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Relabelling the tree preserves the weight with site restrictions. -/
theorem amount_relabel {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
    {f : Space d → ℝ} (hf : Repulsive f) (g : Space d → ℝ) (e : ι ≃ κ)
    (a : Tree ι) : amount (Tree.relabel e a) f g = amount a f g := by
  have := Tree.draw_prob hf
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Tree.Draw d) e
  have he : MeasurePreserving E (Tree.sample ι f) (Tree.sample κ f) :=
    measurePreserving_piCongrLeft (fun _ => Tree.draw f) e
  unfold amount
  rw [← he.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz (i : ι) : E z (e i) = z i :=
    Equiv.piCongrLeft_apply_apply (fun _ => Tree.Draw d) e z i
  simp only [weight]
  rw [Tree.weight_relabel e a z (E z) hz]
  congr 1
  symm
  refine Fintype.prod_equiv e _ _ fun i => ?_
  exact congrArg g (Tree.point_relabel e a z (E z) hz (some i)).symm

end
end MayerRatios.Profile
