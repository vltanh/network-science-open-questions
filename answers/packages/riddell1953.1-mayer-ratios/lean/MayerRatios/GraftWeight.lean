module

public import MayerRatios.GraftPairs

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable [Fintype ι]
variable (U : Finset ι) (a : Tree (Branch U)) (b : Tree (Trunk U)) (r : Option (Trunk U))

/-- The two independent factors left by dropping all cross pairs. -/
def separate (f : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  a.weight f (z ∘ Subtype.val) * b.weight f (z ∘ Subtype.val)

def crossing (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  (∏ i : Branch U, ∏ j : Trunk U, t.pair f z i.val j.val) *
    (∏ i : Trunk U, ∏ j : Branch U, t.pair f z i.val j.val)

lemma prod_split (g : ι → ℝ) :
    (∏ j, g j) = (∏ i : Branch U, g i.val) * ∏ j : Trunk U, g j.val := by
  have h := (Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ U) g).symm
  rw [Subsingleton.elim (Subtype.fintype (fun j => j ∈ U)) (Finset.Subtype.fintype U)] at h
  exact h

lemma factors (z : ι → Draw d) :
    (glue U a b r).weight f z = separate U a b f z * crossing U (glue U a b r) f z := by
  let t := glue U a b r
  have row (i : ι) : (∏ j, t.pair f z i j) =
      (∏ j : Branch U, t.pair f z i j.val) * (∏ j : Trunk U, t.pair f z i j.val) :=
    prod_split U _
  change (∏ i, ∏ j, t.pair f z i j) = _
  rw [prod_split U]
  simp_rw [row]
  simp only [prod_mul_distrib,t,pair_branch,pair_trunk,separate,crossing,Tree.weight]
  ring

lemma crossing_le (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) :
    crossing U t f z ≤ 1 := by
  have hw (α β : Type) [Fintype α] [Fintype β] (g : α → ι) (h : β → ι) :
      (∏ i, ∏ j, t.pair f z (g i) (h j)) ≤ 1 := by
    exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => (t.pair_range hf _ _ _).1)
      fun _ _ => prod_le_one₀ (fun _ _ => (t.pair_range hf _ _ _).1)
        (fun _ _ => (t.pair_range hf _ _ _).2)
  exact (mul_le_of_le_one_left (prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => (t.pair_range hf _ _ _).1) (hw _ _ _ _)).trans (hw _ _ _ _)

lemma separate_nonneg (hf : Repulsive f) (z : ι → Draw d) : 0 ≤ separate U a b f z :=
  mul_nonneg (a.weight_range hf _).1 (b.weight_range hf _).1

lemma weight_le (hf : Repulsive f) (z : ι → Draw d) :
    (glue U a b r).weight f z ≤ separate U a b f z := by
  rw [factors]
  exact mul_le_of_le_one_right (separate_nonneg _ _ _ hf z) (crossing_le _ _ hf z)

lemma weight_eq {z : ι → Draw d} (hl : last U b z r) :
    (glue U a b r).weight f z = separate U a b f z := by
  rw [factors]
  simp only [crossing,pair_cross_left U a b r hl,pair_cross_right U a b r hl,prod_const_one,mul_one]

def divide (U : Finset ι) (d : ℕ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Draw d) (fun i => i ∈ U)

lemma preserving (hf : Repulsive f) :
    MeasurePreserving (divide U d) (sample ι f)
      ((sample (Branch U) f).prod (sample (Trunk U) f)) := by
  have := draw_prob hf
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ => draw f) (fun i => i ∈ U)
  rw [Subsingleton.elim (Subtype.fintype (fun j => j ∈ U)) (Finset.Subtype.fintype U)] at h
  exact h

lemma separate_int (hf : Repulsive f) : Integrable (separate U a b f) (sample ι f) :=
  (preserving U hf).integrable_comp_of_integrable ((a.weight_int hf).mul_prod (b.weight_int hf))

lemma separate_integral (hf : Repulsive f) :
    (∫ z, separate U a b f z ∂sample ι f) = a.integralWeight f * b.integralWeight f := by
  have := draw_prob hf
  have := sample_prob (Branch U) hf
  have := sample_prob (Trunk U) hf
  have hp := (preserving U hf).integral_comp (divide U d).measurableEmbedding
    (fun p => a.weight f p.1 * b.weight f p.2)
  exact hp.trans (integral_prod_mul _ _)

end
end MayerRatios.Graft
