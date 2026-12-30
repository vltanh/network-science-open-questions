module

public import MayerRatios.BreakSum
public import MayerRatios.Initial

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ}

lemma gate_zero (hf : Repulsive f) : gated f g 0 = 1 := by
  have h : gated f g 0 = rooted f 0 := by
    simp [gated,rooted,testedMass,integralWeight,tested]
  rw [h,rooted_base hf]
  norm_num

lemma unique_edge : (univ : Finset (Tree (Fin 1))) = {rootStar (Fin 1)} := by
  ext t
  simp only [mem_univ,mem_singleton,true_iff]
  apply parent_injective
  funext i
  change t.parent i = none
  cases h : t.parent i with
  | none => rfl
  | some j =>
    have he := t.level_step i
    rw [h,level_some,Subsingleton.elim j i] at he
    omega

lemma gate_edge (hf : Repulsive f) (hg : Gate g) :
    gated f g 1 = (∫ x, f x * g x) / mass f := by
  have hw : (rootStar (Fin 1)).tested f g = fun z => g (z 0).1 := by
    funext z
    simp [tested,Tree.weight,rootStar,Tree.pair]
  have := draw_prob hf
  have h := measurePreserving_eval (fun _ : Fin 1 => draw f) 0
  have hm : Measurable (fun w : Draw d => g w.1) := hg.meas.comp measurable_fst
  rw [gated,tsum_fintype,unique_edge,sum_singleton,testedMass,hw]
  norm_num
  calc
    _ = ∫ w : Draw d, g w.1 ∂draw f := by
      conv_rhs =>
        rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = _ := by simpa only [zero_add,sub_zero] using displacement hf 0 g

lemma coeff_one (hf : Repulsive f) (hg : Gate g) :
    coeff f g 1 = (∫ x, f x * g x) / mass f := by
  have h := gate_step hf hg 0
  rw [gate_edge hf hg] at h
  simpa [convolution,rooted_base hf] using h.symm

end
end MayerRatios.Break

namespace MayerRatios

open MeasureTheory

/-- Cutting after the first splittable level gives a renewal with nonnegative coefficients. -/
theorem gateRenewal {d : ℕ} {f g : Space d → ℝ} (hf : Repulsive f) (hg : Gate g) :
    ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ A 0 = (∫ x, f x * g x) / mass f ∧
      Renews (gated f g) A (rooted f) := by
  exact ⟨fun j => Break.coeff f g (j+1),fun _ => Break.coeff_nonneg hf hg _,
    Break.coeff_one hf hg,Break.gate_zero hf,Break.gate_step hf hg⟩

end MayerRatios
