module

public import SphereContributions.Splice

/-! Decomposing every loopless subcubic multigraph without triple edges. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [DecidableEq I] [DecidableEq X]
variable {b : I → Finset X} {E F R A B : Finset I}
variable {e f g : I} {v x y z : X}

omit [DecidableEq X] in
private theorem filter_update (h : e ∉ R) (F : Finset X)
    (p : Finset X → Prop) [DecidablePred p] :
    ((insert e R).filter fun i => p (Function.update b e F i)) =
      if p F then insert e (R.filter fun i => p (b i)) else R.filter fun i => p (b i) := by
  have he : (R.filter fun i => p (Function.update b e F i)) =
      R.filter fun i => p (b i) := by
    refine filter_congr fun i hi => ?_
    rw [Function.update_of_ne (show i ≠ e from fun eq => h (eq ▸ hi))]
  rw [filter_insert, he, Function.update_self]

theorem splice_good (h : goodKernel b E) (hs : R ⊆ E) (hn : e ∉ R) (hxy : x ≠ y)
    (ha : ∀ v ∈ ({x,y} : Finset X), ∃ i ∈ E, i ∉ R ∧ v ∈ b i)
    (hc : #(R.filter fun i => b i = {x,y}) ≤ 1) :
    goodKernel (Function.update b e {x,y}) (insert e R) := by
  have hr := h.subset hs
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with eq | him
    · rw [eq, Function.update_self]
      simp [hxy]
    · rw [Function.update_of_ne (show i ≠ e from fun eq => hn (eq ▸ him))]
      exact hr.1 i him
  · intro u
    rw [filter_update (b := b) hn _ (fun s => u ∈ s)]
    split
    · rename_i hu
      obtain ⟨i,he,hi,hb⟩ := ha u hu
      have htt : (R.filter fun i => u ∈ b i) ⊂ E.filter fun i => u ∈ b i :=
        (ssubset_iff_of_subset (filter_subset_filter _ hs)).mpr
          ⟨i,mem_filter.mpr ⟨he,hb⟩, fun h' => hi (mem_filter.mp h').1⟩
      exact (card_insert_le _ _).trans (Nat.succ_le_of_lt
        ((card_lt_card htt).trans_le (h.2.1 u)))
    · exact hr.2.1 u
  · intro p
    rw [filter_update (b := b) hn _ (fun s => s = p)]
    split
    · rename_i hp
      subst p
      exact (card_insert_le _ _).trans (by omega)
    · exact hr.2.2 p

private theorem incident_rest (hu : E.filter (fun i => v ∈ b i) = F) :
    v ∉ (E \ F).biUnion b := by
  intro h
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hi).2 (hu ▸ mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hv⟩)

private theorem join_three {c : I → Finset X}
    (h : goodKernel b E) (hu : E.filter (fun i => v ∈ b i) = {e,f,g})
    (hef : e ≠ f) (he : b e = {v,x}) (hf : b f = {v,y})
    (hx : v ≠ x) (hy : v ≠ y) (hc : c e = {x,y})
    (hag : ∀ i ∈ E \ {e,f,g}, c i = b i)
    (hu' : A ∪ B = insert e (E \ {e,f,g})) (heA : e ∈ A)
    (ha : forest c A) (hb : forest c B) :
    ∃ U W, U ∪ W = E ∧ forest b U ∧ forest b W := by
  have hg := mem_filter.mp (show g ∈ E.filter (fun i => v ∈ b i) by rw [hu];simp)
  have sub : ({e,f,g} : Finset I) ⊆ E := hu ▸ filter_subset _ _
  have outside : e ∉ E \ {e,f,g} := by simp
  have eq : A.erase e ∪ B.erase e = E \ {e,f,g} := by
    rw [← erase_union_distrib, hu', erase_insert outside]
  have hsA : A.erase e ⊆ E \ {e,f,g} := by rw [← eq]; exact subset_union_left
  have hsB : B.erase e ⊆ E \ {e,f,g} := by rw [← eq]; exact subset_union_right
  have hv := incident_rest hu
  have fresh {T : Finset I} (ht : T ⊆ E \ {e,f,g}) : v ∉ T.biUnion b := by
    intro hn
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hn
    exact hv (mem_biUnion.mpr ⟨i,ht hi,hv'⟩)
  have hA : forest c (insert e (A.erase e)) := by rw [insert_erase heA]; exact ha
  have hB := (hb.subset (erase_subset e B)).agree (fun _ hi => hag _ (hsB hi))
  refine ⟨insert f (insert e (A.erase e)), insert g (B.erase e), ?_,
    hA.expand hef (fun i hi => hag _ (hsA hi)) (fresh hsA) he hf hx hy hc,
    hB.attach (h.1 g hg.1) hg.2 (fresh hsB)⟩
  calc
    _ = ({e,f,g} : Finset I) ∪ (A.erase e ∪ B.erase e) := by ext; simp; tauto
    _ = E := by rw [eq, union_sdiff_of_subset sub]

/-- A covering by forests for maximum degree three and edge multiplicity at most two. -/
theorem forest_cover (h : goodKernel b E) :
    ∃ A B, A ∪ B = E ∧ forest b A ∧ forest b B := by
  induction E using Finset.strongInductionOn generalizing b with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with hem | ⟨i,hi⟩
    · have emp : forest b ∅ := by simp [forest]
      exact ⟨∅,∅,by simp [hem],emp,emp⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(b i) by rw [h.1 i hi]; omega)
    let D := E.filter fun j => v ∈ b j
    have hD : i ∈ D := mem_filter.mpr ⟨hi,hv⟩
    have szD : #D ≤ 3 := h.2.1 v
    have loD : 0 < #D := card_pos.mpr ⟨i,hD⟩
    have sub : D ⊆ E := filter_subset _ _
    have hrest : E \ D ⊂ E := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨i,hi, fun hi' => (mem_sdiff.mp hi').2 hD⟩
    have fresh := incident_rest (show E.filter (fun i => v ∈ b i) = D from rfl)
    have hfresh {T : Finset I} (ht : T ⊆ E \ D) : v ∉ T.biUnion b := by
      intro hn
      obtain ⟨k,hk,hv'⟩ := mem_biUnion.mp hn
      exact fresh (mem_biUnion.mpr ⟨k,ht hk,hv'⟩)
    rcases (show #D = 1 ∨ #D = 2 ∨ #D = 3 by omega) with hd | hd | hd
    · obtain ⟨A,B,hu,hA,hB⟩ := ih _ hrest (h.subset sdiff_subset)
      obtain ⟨e,he⟩ := card_eq_one.mp hd
      have hm := mem_filter.mp (show e ∈ D by rw [he];simp)
      have missing := hfresh (T := A) (by rw [←hu]; exact subset_union_left)
      exact ⟨insert e A,B,by
        rw [insert_union,hu,← singleton_union,← he,union_sdiff_of_subset sub],
        hA.attach (h.1 _ hm.1) hm.2 missing,hB⟩
    · obtain ⟨A,B,hu,hA,hB⟩ := ih _ hrest (h.subset sdiff_subset)
      obtain ⟨e,f,_,he⟩ := card_eq_two.mp hd
      have hm := mem_filter.mp (show e ∈ D by rw [he];simp)
      have hn := mem_filter.mp (show f ∈ D by rw [he];simp)
      have missA := hfresh (T := A) (by rw [←hu]; exact subset_union_left)
      have missB := hfresh (T := B) (by rw [←hu]; exact subset_union_right)
      refine ⟨insert e A,insert f B,?_,hA.attach (h.1 _ hm.1) hm.2 missA,
        hB.attach (h.1 _ hn.1) hn.2 missB⟩
      calc
        _ = D ∪ (A ∪ B) := by ext; rw [he]; simp; tauto
        _ = E := by rw [hu,union_sdiff_of_subset sub]
    · obtain ⟨i₁,i₂,i₃,h₁,h₂,h₃,hd'⟩ := card_eq_three.mp hd
      obtain ⟨e,f,g,x,y,hp,hef,_,_,hx,hy,hxy,he,hf,ht⟩ :=
        splice_choice h hd' h₁ h₂ h₃
      have hu : D = {e,f,g} := hd'.trans hp.symm
      rw [←hd'] at ht
      have heD : e ∈ D := by rw [hu]; simp
      have hfD : f ∈ D := by rw [hu]; simp
      have hn : e ∉ E \ D := fun he' => (mem_sdiff.mp he').2 heD
      let c := Function.update b e ({x,y} : Finset X)
      have hc : goodKernel c (insert e (E \ D)) := by
        apply splice_good h sdiff_subset hn hxy _ ht
        intro w hw
        rcases mem_insert.mp hw with rfl | hh
        · exact ⟨e,sub heD,hn,by simp [he]⟩
        · exact ⟨f,sub hfD,fun h' => (mem_sdiff.mp h').2 hfD,by simp [hf,mem_singleton.mp hh]⟩
      have small : insert e (E \ D) ⊂ E := by
        apply (ssubset_iff_of_subset (insert_subset (sub heD) sdiff_subset)).mpr
        exact ⟨f,sub hfD, fun hh => (mem_sdiff.mp
          ((mem_insert.mp hh).resolve_left hef.symm)).2 hfD⟩
      obtain ⟨A,B,hAB,hA,hB⟩ := ih _ small hc
      have hg (i : I) (hi : i ∈ E \ {e,f,g}) : c i = b i := by
        rw [←hu] at hi
        exact Function.update_of_ne (show i ≠ e from fun eq => hn (eq ▸ hi)) _ _
      have hu' : E.filter (fun t => v ∈ b t) = {e,f,g} := hu
      have heAB : e ∈ A ∪ B := hAB.symm ▸ mem_insert_self _ _
      rw [hu] at hAB
      rcases mem_union.mp heAB with heA | heB
      · exact join_three h hu' hef he hf hx hy (Function.update_self e {x,y} b) hg hAB heA hA hB
      · exact join_three h hu' hef he hf hx hy (Function.update_self e {x,y} b) hg
          ((union_comm B A).trans hAB) heB hB hA

end

end SphereContributions
