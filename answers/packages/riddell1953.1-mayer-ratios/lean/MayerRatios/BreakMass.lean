module

public import MayerRatios.BreakFactor
public import MayerRatios.TestIdentity

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ} {f g : Space d → ℝ}

variable [Fintype ι] [Fintype κ] {k : ℕ}

def blockMass (t : Tree ι) (f g : Space d → ℝ) : ℝ :=
  ∫ z, block t f g z ∂sample ι f

def coeff (f g : Space d → ℝ) (n : ℕ) : ℝ :=
  (∑ t : Tree (Fin n), blockMass t f g) / n.factorial

lemma coeff_nonneg (hf : Repulsive f) (hg : Gate g) (n : ℕ) : 0 ≤ coeff f g n := by
  refine div_nonneg (sum_nonneg fun t _ => integral_nonneg fun z => ?_) (by positivity)
  exact ite_nonneg (Test.bounded t hf hg z).1 le_rfl

lemma test_int (hf : Repulsive f) (hg : Gate g) (t : Tree ι) :
    Integrable (t.tested f g) (sample ι f) := by
  have := sample_prob ι hf
  exact unit_int (Test.meas t hf hg) (Test.bounded t hf hg)

lemma block_int (hf : Repulsive f) (hg : Gate g) (t : Tree ι) :
    Integrable (block t f g) (sample ι f) :=
  (test_int hf hg t).indicator (irred_meas t)

lemma block_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) :
    block (relabel e t) f g w = block t f g z := by
  rw [block,block,irred_relabel e t z w hz,tested,tested,weight_relabel e t z w hz]
  congr 2
  refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
  simp only [parent_relabel,Option.map_eq_none_iff,hz]

lemma blockMass_relabel (hf : Repulsive f) (e : ι ≃ κ) (t : Tree ι) :
    blockMass (relabel e t) f g = blockMass t f g := by
  have := draw_prob hf
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Draw d) e
  have he : MeasurePreserving E (sample ι f) (sample κ f) :=
    measurePreserving_piCongrLeft (fun _ => draw f) e
  unfold blockMass
  rw [← he.integral_comp E.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun z => block_relabel e t z (E z)
    (fun i => Equiv.piCongrLeft_apply_apply (fun _ => Draw d) e z i))

lemma sum_block (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ t : Tree ι, blockMass t f g =
      (Fintype.card ι).factorial * coeff f g (Fintype.card ι) := by
  rw [coeff,mul_div_cancel₀ _ (show ((Fintype.card ι).factorial : ℝ) ≠ 0 by positivity)]
  exact Fintype.sum_equiv (relabel (Fintype.equivFin ι)) _ _
    fun t => (blockMass_relabel hf _ t).symm

def blockAmount (f g : Space d → ℝ) (p : Split ι k) :=
  p.2.1.integralWeight f * blockMass p.2.2 f g

lemma blockCost_int (hf : Repulsive f) (hg : Gate g) (p : Split ι k) :
    Integrable (blockCost f g p) (sample ι f) :=
  (preserving p.1.val hf).integrable_comp_of_integrable
    ((p.2.1.weight_int hf).mul_prod (block_int hf hg p.2.2))

lemma blockCost_amount (hf : Repulsive f) (p : Split ι k) :
    (∫ z, blockCost f g p z ∂sample ι f) = blockAmount f g p := by
  have := draw_prob hf
  have := sample_prob (Branch p.1.val) hf
  have := sample_prob (Trunk p.1.val) hf
  have hp := (preserving p.1.val hf).integral_comp (divide p.1.val d).measurableEmbedding
    (fun z => p.2.1.weight f z.1 * block p.2.2 f g z.2)
  exact hp.trans (integral_prod_mul _ _)

end
end MayerRatios.Break
