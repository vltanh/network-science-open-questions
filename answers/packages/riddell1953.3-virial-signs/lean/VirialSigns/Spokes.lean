module

public import VirialSigns.Defs

/-! Signed sums of spoke subsets touching prescribed labels. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

theorem spoke_image (label : E → I) (S : Finset E) (D : Finset I) :
    spokeSum label D S = if S.image label = D then (-1)^D.card else 0 := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    by_cases h : D = ∅
    · simp [spokeSum,hits,h]
    · simp [spokeSum,hits,h,Ne.symm h]
  | @insert e S he ih =>
    have hstep : ∑ T ∈ S.powerset, hits label D (insert e T) =
        -spokeSum label (D.erase (label e)) S := by
      unfold spokeSum
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro T hT
      have het : e ∉ T := fun heT => he ((mem_powerset.mp hT) heT)
      simp only [hits,image_insert,subset_insert_iff,card_insert_of_notMem het,pow_succ]
      split <;> ring
    unfold spokeSum
    rw [sum_powerset_insert he,hstep,← sub_eq_add_neg]
    change spokeSum label D S - spokeSum label _ S = _
    rw [ih,ih,image_insert]
    by_cases hd : label e ∈ D
    · by_cases hv : label e ∈ S.image label
      · have hn : S.image label ≠ D.erase (label e) := by
          intro h
          rw [h] at hv
          exact notMem_erase _ _ hv
        simp [insert_eq_of_mem hv,hn]
      · have hn : S.image label ≠ D := fun h => hv (h.symm ▸ hd)
        have heq : insert (label e) (S.image label) = D ↔ S.image label = D.erase (label e) := by
          constructor
          · intro h
            rw [← h,erase_insert hv]
          · intro h
            rw [h,insert_erase hd]
        simp only [hn,heq,↓reduceIte]
        split
        · rw [← card_erase_add_one hd,pow_succ]
          ring
        · simp
    · have hn : insert (label e) (S.image label) ≠ D :=
        fun h => hd (h ▸ mem_insert_self _ _)
      simp [erase_eq_of_notMem hd,hn]

private theorem restricted (label : E → I) (D : Finset I) (A S : Finset E) (h : A ⊆ S) :
    (∑ T ∈ S.powerset, if T ⊆ A then hits label D T else 0) = spokeSum label D A := by
  rw [← sum_filter]
  have eq : {T ∈ S.powerset | T ⊆ A} = A.powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun t => ⟨t.trans h,t⟩⟩
  rw [eq]
  rfl

/-- Leaf ends force a nonempty choice in each required class. A single
available interior spoke annihilates the corresponding term. -/
theorem leaf_sum (label : E → I) (D : Finset I) (A B : Finset E)
    (hn : D.Nonempty) (hd : Disjoint A B) :
    leafSum label D A B =
      (if (A ∪ B).image label = D then (-1)^D.card else 0) -
      (if A.image label = D then (-1)^D.card else 0) -
      (if B.image label = D then (-1)^D.card else 0) := by
  rw [← spoke_image,← spoke_image,← spoke_image,
    ← restricted label D A (A ∪ B) subset_union_left,
    ← restricted label D B (A ∪ B) subset_union_right]
  unfold leafSum spokeSum
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases ha : T ⊆ A
  · by_cases hb : T ⊆ B
    · have ht : T = ∅ := by
        apply subset_empty.mp
        rw [← disjoint_iff_inter_eq_empty.mp hd]
        exact subset_inter ha hb
      simp [ht,hits,hn.ne_empty]
    · simp [ha,hb]
  · by_cases hb : T ⊆ B <;> simp [ha,hb]

private def signChoice (T : Finset E) : ℤ := if T.Nonempty then (-1)^T.card else 0

private theorem sign_sum (A : Finset E) :
    ∑ T ∈ A.powerset, signChoice T = if A.Nonempty then -1 else 0 := by
  let c := fun _ : E => ()
  have h (T : Finset E) : signChoice T = hits c {()} T := by
    have he : {()} ⊆ T.image c ↔ T.Nonempty := by
      simp [singleton_subset_iff,c,Finset.Nonempty]
    simp only [signChoice,hits,he]
  simp_rw [h]
  change spokeSum c {()} A = _
  rw [spoke_image]
  have hc : A.image c = {()} ↔ A.Nonempty := by
    constructor
    · intro h
      exact (image_nonempty.mp (h.symm ▸ singleton_nonempty _))
    · intro ha
      ext x
      simpa [c,Finset.Nonempty] using ha
  simp [hc]

private def duplicated (x : E) : Finset E × Finset E := ({x},{x})

/-- Block spoke weight, including the subtraction for both roots attached
only at the same vertex. -/
theorem block_sum (A B : Finset E) :
    blockSum A B = (if A.Nonempty ∧ B.Nonempty then 1 else 0) - ((A ∩ B).card : ℤ) := by
  let S := A.powerset ×ˢ B.powerset
  let D := (A ∩ B).image duplicated
  have sub : D ⊆ S := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    simpa [S,duplicated,singleton_subset_iff] using hx
  have inj : Function.Injective (duplicated (E := E)) := by
    intro a b he
    simpa [duplicated] using he
  have count : ∑ r ∈ S, (if r ∈ D then (1:ℤ) else 0) = ((A ∩ B).card : ℤ) := by
    rw [sum_boole, filter_mem_eq_inter,inter_eq_right.mpr sub, card_image_of_injective _ inj]
  have both : ∑ r ∈ S, signChoice r.1 * signChoice r.2 =
      if A.Nonempty ∧ B.Nonempty then 1 else 0 := by
    unfold S
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul, sign_sum, sign_sum]
    by_cases ha : A.Nonempty <;> by_cases hb : B.Nonempty <;> simp [ha,hb]
  rw [← both,← count,← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨X,Y⟩ hr
  change (X,Y) ∈ S at hr
  obtain ⟨hx,hy⟩ := mem_product.mp hr
  have sx := mem_powerset.mp hx
  have sy := mem_powerset.mp hy
  by_cases bad : (X,Y) ∈ D
  · obtain ⟨a,_,h⟩ := mem_image.mp bad
    simp only [duplicated,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [signChoice,bad]
  · have hn (x : X.Nonempty) (y : Y.Nonempty) : 2 ≤ (X ∪ Y).card := by
      have h0 := card_pos.mpr (x.mono (subset_union_left (s₂ := Y)))
      by_contra h1
      obtain ⟨a,ha⟩ := card_eq_one.mp (by omega : (X ∪ Y).card = 1)
      have hA : X = {a} := (subset_singleton_iff.mp (ha ▸ subset_union_left)).resolve_left x.ne_empty
      have hB : Y = {a} := (subset_singleton_iff.mp (ha ▸ subset_union_right)).resolve_left y.ne_empty
      subst X Y
      exact bad (mem_image.mpr ⟨a,mem_inter.mpr
        ⟨singleton_subset_iff.mp sx,singleton_subset_iff.mp sy⟩,rfl⟩)
    by_cases ha : X.Nonempty <;> by_cases hb : Y.Nonempty
    · simp [signChoice,bad,ha,hb,hn ha hb]
    all_goals simp [signChoice,bad,ha,hb]

end

end VirialSigns
