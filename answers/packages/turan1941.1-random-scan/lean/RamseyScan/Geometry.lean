module

public import RamseyScan.Bounds

public section

namespace RamseyScan

open Finset

theorem first_pairs {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels + 1 ≤ 2^(L+1) := by
  classical
  induction L generalizing K labels with
  | zero =>
    have le : ∀ e ∈ labels, ∀ f ∈ labels, rank e ≤ rank f := by
      intro e he f hf
      obtain ⟨_,S,hs,hd,_,hmin⟩ := h e he
      obtain ⟨_,U,hu,_,hfu,_⟩ := h f hf
      have hks := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hd))
      exact hmin _ hf ((hfu.trans hu).trans hks)
    have sm : #labels ≤ 1 := card_le_one.mpr (fun e he f hf =>
      hr he hf (le_antisymm (le e he f hf) (le f hf e he)))
    omega
  | succ L ih =>
    rcases labels.eq_empty_or_nonempty with rfl | hne
    · simpa using Nat.one_le_pow (L+1+1) 2 (by decide)
    obtain ⟨a,ha,least⟩ := exists_min_image labels rank hne
    obtain ⟨hcard,S,hs,_,has,_⟩ := h a ha
    obtain ⟨u,v,_,he⟩ := card_eq_two.mp hcard
    have hpair : {u,v} ⊆ K := he ▸ has.trans hs
    let skips (x : α) := labels.filter fun e =>
      ∃ U ⊆ K, #(K \ U) ≤ L+1 ∧ e ⊆ U ∧ x ∉ U ∧
        ∀ f ∈ labels, f ⊆ U → rank e ≤ rank f
    have smaller : ∀ x ∈ K, #(skips x) + 1 ≤ 2^(L+1) := by
      intro x hx
      have sub : skips x ⊆ labels := filter_subset _ _
      apply ih (K.erase x) (skips x) (hr.mono sub)
      intro e he'
      obtain ⟨he',U,hU,hd,hs',hn,hmin⟩ := mem_filter.mp he'
      have hU' := subset_erase.mpr ⟨hU,hn⟩
      refine ⟨(h e he').1,U,hU',?_,hs',fun f hf => hmin f (sub hf)⟩
      have h₁ := card_sdiff_add_card_eq_card hU
      have h₂ := card_sdiff_add_card_eq_card hU'
      have h₃ := card_erase_add_one hx
      omega
    have sub : labels ⊆ insert a (skips u ∪ skips v) := by
      intro e he'
      by_cases heq : e = a
      · exact mem_insert.mpr (.inl heq)
      obtain ⟨_,U,hU,hd,hs',hmin⟩ := h e he'
      apply mem_insert.mpr
      right
      apply mem_union.mpr
      by_cases hu : u ∈ U
      · right
        refine mem_filter.mpr ⟨he',U,hU,hd,hs',?_,hmin⟩
        intro hv
        have haU : a ⊆ U := by
          rw [he]
          exact insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
        exact heq (hr he' ha (le_antisymm (hmin _ ha haU) (least _ he')))
      · exact .inl (mem_filter.mpr ⟨he',U,hU,hd,hs',hu,hmin⟩)
    have hu := smaller u (hpair (by simp))
    have hv := smaller v (hpair (by simp))
    have h₁ := card_le_card sub
    have h₂ := card_insert_le a (skips u ∪ skips v)
    have h₃ := card_union_le (skips u) (skips v)
    rw [pow_succ]
    omega

theorem old_identity {α : Type} [DecidableEq α] (A : Finset α) (F : List (Finset α)) :
    oldVertices A F + #(A ∪ F.toFinset.biUnion id) = #A + (F.map Finset.card).sum := by
  induction F generalizing A with
  | nil => simp [oldVertices]
  | cons B F ih =>
    simp only [oldVertices,List.toFinset_cons,biUnion_insert,id,← union_assoc,
      List.map_cons,List.sum_cons]
    have h := ih (A ∪ B)
    have hc := card_union_add_card_inter A B
    omega

theorem first_pairs_quad {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels ≤ L*(L+1)+1 := by
  have miss : ∀ A ⊆ labels, A.Nonempty →
      ∃ e ∈ A, ∃ S : Finset α, #(K \ S) ≤ L ∧ e ⊆ S ∧
        ∀ f ∈ A, f ≠ e → ∃ y ∈ K \ S, y ∈ f := by
    intro A hA hne
    obtain ⟨e,he,last⟩ := exists_max_image A rank hne
    obtain ⟨_,S,_,hd,heS,hmin⟩ := h e (hA he)
    refine ⟨e,he,S,hd,heS,?_⟩
    intro f hf hne'
    have hn : ¬ f ⊆ S := fun hs =>
      hne' (hr (hA hf) (hA he) (le_antisymm (last f hf) (hmin f (hA hf) hs)))
    obtain ⟨y,hy,hn'⟩ := not_subset.mp hn
    obtain ⟨_,U,hu,_,hfu,_⟩ := h f (hA hf)
    exact ⟨y,mem_sdiff.mpr ⟨hu (hfu hy),hn'⟩,hy⟩
  let incident (x : α) := labels.filter fun e => x ∈ e
  have deg : ∀ x, #(incident x) ≤ L+1 := by
    intro x
    rcases (incident x).eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨e,he,S,hd,heS,hmiss⟩ := miss (incident x) (filter_subset _ _) hne
    let star := (K \ S).image fun y => ({x,y} : Finset α)
    have sub : incident x ⊆ insert e star := by
      intro f hf
      rcases eq_or_ne f e with rfl | hne'
      · exact mem_insert_self _ _
      obtain ⟨y,hy,hyf⟩ := hmiss f hf hne'
      obtain ⟨hf',hxf⟩ := mem_filter.mp hf
      have hxy : x ≠ y := by
        rintro rfl
        exact (mem_sdiff.mp hy).2 (heS (mem_filter.mp he).2)
      have hsub : ({x,y} : Finset α) ⊆ f :=
        insert_subset_iff.mpr ⟨hxf,singleton_subset_iff.mpr hyf⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [(h f hf').1,card_pair hxy])
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,hy,heq⟩))
    exact (card_le_card sub).trans ((card_insert_le e star).trans
      (Nat.add_le_add_right (card_image_le.trans hd) _))
  rcases labels.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨e,_,S,hd,_,hmiss⟩ := miss labels Subset.rfl hne
  have sub : labels ⊆ insert e ((K \ S).biUnion incident) := by
    intro f hf
    by_cases heq : f = e
    · exact mem_insert.mpr (.inl heq)
    obtain ⟨y,hy,hyf⟩ := hmiss f hf heq
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hf,hyf⟩⟩))
  have sum := sum_le_card_nsmul (K \ S) (fun x => #(incident x)) (L+1)
    (fun x _ => deg x)
  rw [smul_eq_mul] at sum
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_biUnion_le.trans (sum.trans (Nat.mul_le_mul_right (L+1) hd))) _))

end RamseyScan
