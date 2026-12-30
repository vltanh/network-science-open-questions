module

public import MayerRatios.GhostDeleteTree
public import MayerRatios.GraftWeight

@[expose] public section

namespace MayerRatios.Ghost.Delete

open Finset MeasureTheory MayerRatios.Tree
open Graft (Branch Trunk)
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}
variable (S : Finset ι) (a : Tree (Branch S)) (p : Choices S)

lemma level_in (i : Option (Branch S)) :
    (enlarge S a p).level (i.map Subtype.val) = a.level i := by
  cases i with
  | none => rfl
  | some j => exact depth_in S a p j

lemma point_in (z : ι → Draw d) (i : Option (Branch S)) :
    (enlarge S a p).point z (i.map Subtype.val) = a.point (z ∘ Subtype.val) i := by
  unfold point
  rw [level_in]
  generalize a.level i = n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | none => rfl
    | some j => simp only [Option.map_some,climb,parent_in,Function.comp_apply,ih]

lemma tag_in (z : ι → Draw d) (i : Option (Branch S)) :
    tag z (i.map Subtype.val) = tag (z ∘ Subtype.val) i := by
  cases i <;> rfl

lemma pair_in (z : ι → Draw d) (i j : Branch S) :
    (enlarge S a p).pair f z i.val j.val = a.pair f (z ∘ Subtype.val) i j := by
  have h : i.val ≠ j.val ↔ i ≠ j := Subtype.val_injective.ne_iff
  have hp (k : Branch S) :
      (enlarge S a p).point z (some k.val) = a.point (z ∘ Subtype.val) (some k) :=
    point_in S a p z (some k)
  simp only [Tree.pair,h,depth_in,parent_in,tag_in S,hp,Function.comp_apply]

lemma weights (z : ι → Draw d) :
    (∏ i ∈ S, ∏ j ∈ S, (enlarge S a p).pair f z i j) = a.weight f (z ∘ Subtype.val) := by
  rw [← prod_coe_sort]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_coe_sort]
  exact prod_congr rfl fun j _ => pair_in S a p z i j

variable [Fintype ι]

def amount (t : Tree ι) (f : Space d → ℝ) :=
  ∫ z, ∏ i ∈ S, ∏ j ∈ S, t.pair f z i j ∂sample ι f

/-- The draws of temporary leaves integrate to one. -/
lemma amount_enlarge (hf : Repulsive f) :
    amount S (enlarge S a p) f = a.integralWeight f := by
  have := sample_prob (Branch S) hf
  have := sample_prob (Trunk S) hf
  have h := (Graft.preserving S hf).integral_comp (Graft.divide S d).measurableEmbedding
    (fun q => a.weight f q.1)
  rw [integral_fun_fst,probReal_univ,one_smul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  exact .of_forall fun z => weights S a p z

end
end MayerRatios.Ghost.Delete
