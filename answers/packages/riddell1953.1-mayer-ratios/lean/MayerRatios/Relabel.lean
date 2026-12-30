module

public import MayerRatios.TreeBase

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ} {f : Space d → ℝ}

def relabelOne (e : ι ≃ κ) (t : Tree ι) : Tree κ where
  parent i := (t.parent (e.symm i)).map e
  depth i := t.depth (e.symm i)
  step i := by
    rw [t.step]
    cases t.parent (e.symm i) <;> simp

/-- Relabel the nonroot vertices, carrying each incidence with its label. -/
def relabel (e : ι ≃ κ) : Tree ι ≃ Tree κ where
  toFun := relabelOne e
  invFun := relabelOne e.symm
  left_inv t := by
    apply parent_injective
    funext i
    simp [relabelOne]
  right_inv t := by
    apply parent_injective
    funext i
    simp [relabelOne]

@[simp] lemma parent_relabel (e : ι ≃ κ) (t : Tree ι) (i : ι) :
    (relabel e t).parent (e i) = (t.parent i).map e := by
  simp [relabel,relabelOne]

@[simp] lemma depth_relabel (e : ι ≃ κ) (t : Tree ι) (i : ι) :
    (relabel e t).depth (e i) = t.depth i := by
  simp [relabel,relabelOne]

@[simp] lemma level_relabel (e : ι ≃ κ) (t : Tree ι) (v : Option ι) :
    (relabel e t).level (v.map e) = t.level v := by cases v <;> simp

lemma point_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) (v : Option ι) :
    (relabel e t).point w (v.map e) = t.point z v := by
  unfold point
  rw [level_relabel]
  generalize t.level v = n
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | none => rfl
    | some i => simp only [Option.map_some,climb,parent_relabel,hz,ih]

lemma tag_relabel (e : ι ≃ κ) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) (v : Option ι) :
    tag w (v.map e) = tag z v := by cases v <;> simp [tag,hz]

lemma pair_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) (i j : ι) :
    (relabel e t).pair f w (e i) (e j) = t.pair f z i j := by
  have hp (k : ι) : (relabel e t).point w (some (e k)) = t.point z (some k) :=
    point_relabel e t z w hz (some k)
  simp only [pair,depth_relabel,parent_relabel,hz,tag_relabel e z w hz,hp,e.injective.ne_iff]

variable [Fintype ι] [Fintype κ]

lemma weight_relabel (e : ι ≃ κ) (t : Tree ι) (z : ι → Draw d) (w : κ → Draw d)
    (hz : ∀ i, w (e i) = z i) :
    (relabel e t).weight f w = t.weight f z := by
  refine (Fintype.prod_equiv e _ _ (fun i => ?_)).symm
  exact Fintype.prod_equiv e _ _ fun j => (pair_relabel e t z w hz i j).symm

lemma integral_relabel (hf : Repulsive f) (e : ι ≃ κ) (t : Tree ι) :
    (relabel e t).integralWeight f = t.integralWeight f := by
  have := draw_prob hf
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Draw d) e
  have he : MeasurePreserving E (sample ι f) (sample κ f) :=
    measurePreserving_piCongrLeft (fun _ => draw f) e
  unfold integralWeight
  rw [← he.integral_comp E.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun z => weight_relabel e t z (E z)
    (fun i => Equiv.piCongrLeft_apply_apply (fun _ => Draw d) e z i))

lemma sum_integral (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ t : Tree ι, t.integralWeight f =
      (Fintype.card ι).factorial * rooted f (Fintype.card ι) := by
  rw [rooted,tsum_fintype,mul_div_cancel₀ _ (show ((Fintype.card ι).factorial : ℝ) ≠ 0
    by positivity)]
  exact Fintype.sum_equiv (relabel (Fintype.equivFin ι)) _ _
    fun t => (integral_relabel hf _ t).symm

end
end MayerRatios.Tree
