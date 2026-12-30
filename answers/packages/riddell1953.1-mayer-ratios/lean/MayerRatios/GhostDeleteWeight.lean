module

public import MayerRatios.GhostDeleteTree
public import MayerRatios.GraftWeight

@[expose] public section

namespace MayerRatios.Ghost.Delete

open Finset MeasureTheory MayerRatios.Tree
open Graft (Branch Trunk)
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f g : Space d → ℝ}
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

lemma choice_in (z : ι → Draw d) (i j : Branch S) :
    Profile.choice (enlarge S a p) f g z i.val j.val =
    Profile.choice a f g (z ∘ Subtype.val) i j := by
  have he : (enlarge S a p).point z (some i.val) = a.point (z ∘ Subtype.val) (some i) :=
    point_in S a p z (some i)
  simp only [Profile.choice,Profile.checkSites,pair_in,he,Subtype.val_injective.eq_iff]
  congr! 3

lemma weights (z : ι → Draw d) :
    (∏ i ∈ S, ∏ j ∈ S, Profile.choice (enlarge S a p) f g z i j) =
      Profile.weight a f g (z ∘ Subtype.val) := by
  rw [← prod_coe_sort,← Profile.total_choice]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_coe_sort]
  exact prod_congr rfl fun j _ => choice_in S a p z i j

variable [Fintype ι]

def amount (t : Tree ι) (f g : Space d → ℝ) :=
  ∫ z, ∏ i ∈ S, ∏ j ∈ S, Profile.choice t f g z i j ∂sample ι f

/-- The draws of temporary leaves integrate to one. -/
lemma amount_enlarge (hf : Repulsive f) (g : Space d → ℝ) :
    amount S (enlarge S a p) f g = Profile.amount a f g := by
  have := sample_prob (Branch S) hf
  have := sample_prob (Trunk S) hf
  have h := (Graft.preserving S hf).integral_comp (Graft.divide S d).measurableEmbedding
    (fun q => Profile.weight a f g q.1)
  rw [integral_fun_fst,probReal_univ,one_smul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  exact .of_forall fun z => weights S a p z

end
end MayerRatios.Ghost.Delete
