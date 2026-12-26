module

public import FourSets.Three

public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private def Good (V : Pts) (E : Fam) (t : ℕ) (D A B C F : Pts) : Prop :=
  ∃ T d, Pick V E t T ∧ d ∈ D ∧ Meets (insert d T) A ∧
    Meets (insert d T) B ∧ Meets (insert d T) C ∧ Meets (insert d T) F

private theorem Good.first (h : Good V E t D A B C F) : Good V E t D B A C F := by
  unfold Good at *
  exact h.imp fun _ h => h.imp fun _ h => by tauto

private theorem Good.mid (h : Good V E t D A B C F) : Good V E t D A C B F := by
  unfold Good at *
  exact h.imp fun _ h => h.imp fun _ h => by tauto

private theorem Good.last (h : Good V E t D A B C F) : Good V E t D A B F C := by
  unfold Good at *
  exact h.imp fun _ h => h.imp fun _ h => by tauto

private theorem Good.rev (h : Good V E t D A B C F) : Good V E t D C F A B :=
  h.mid.first.last.mid

private theorem shared_aux (h : Tiles V E 0 t) (hd : #D = 3)
    (hc : C ⊆ D ∪ V) (hf : F ⊆ D ∪ V) (nc : #C = 3) (nf : #F = 3)
    (hx : x ∈ D) (ha : x ∈ A) (hb : x ∈ B)
    (bad : ¬Good V E t D A B C F) : D.erase x ⊆ C ∧ D.erase x ⊆ F := by
  have o := h.options le_rfl (by omega)
  have hC : C \ D ⊆ V := by grind
  have hF : F \ D ⊆ V := by grind
  have h₁ : x ∉ C := by
    intro hx'
    by_cases h' : x ∈ F
    · obtain ⟨T,ht⟩ := o.any
      exact bad ⟨_,x,ht,hx,⟨_,mem_insert_self ..,ha⟩,⟨_,mem_insert_self ..,hb⟩,
        ⟨_,mem_insert_self ..,hx'⟩,⟨_,mem_insert_self ..,h'⟩⟩
    have nF : 0 < #(F \ D) := by
      have hs : ¬F ⊆ D := fun hs => h' ((eq_of_subset_of_card_le hs (by omega)).symm ▸ hx)
      exact card_pos.mpr (sdiff_nonempty.mpr hs)
    obtain ⟨T,ht,hm⟩ := o.meet hF nF
    exact bad ⟨_,x,ht,hx,⟨_,mem_insert_self ..,ha⟩,⟨_,mem_insert_self ..,hb⟩,
      ⟨_,mem_insert_self ..,hx'⟩,(hm.weaken sdiff_subset).mono (subset_insert _ _)⟩
  have nC : 0 < #(C \ D) := by
    have hs : ¬C ⊆ D := fun hs => h₁ ((eq_of_subset_of_card_le hs (by omega)).symm ▸ hx)
    exact card_pos.mpr (sdiff_nonempty.mpr hs)
  have h₂ : x ∉ F := by
    intro hx'
    obtain ⟨T,ht,hm⟩ := o.meet hC nC
    exact bad ⟨_,x,ht,hx,⟨_,mem_insert_self ..,ha⟩,⟨_,mem_insert_self ..,hb⟩,
      (hm.weaken sdiff_subset).mono (subset_insert _ _),⟨_,mem_insert_self ..,hx'⟩⟩
  have nF : 0 < #(F \ D) := by
    have hs : ¬F ⊆ D := fun hs => h₂ ((eq_of_subset_of_card_le hs (by omega)).symm ▸ hx)
    exact card_pos.mpr (sdiff_nonempty.mpr hs)
  have hi : #(C \ D) + #(F \ D) ≤ 2 := by
    by_contra! ht
    obtain ⟨T,hp,hm,hm'⟩ := o.pair hC hF nC nF ht
    exact bad ⟨_,x,hp,hx,⟨_,mem_insert_self ..,ha⟩,⟨_,mem_insert_self ..,hb⟩,
      (hm.weaken sdiff_subset).mono (subset_insert _ _),
      (hm'.weaken sdiff_subset).mono (subset_insert _ _)⟩
  have dd := card_erase_add_one hx
  have h₃ : C ∩ D = D.erase x := by
    exact eq_of_subset_of_card_le (by grind)
      (by have := card_sdiff_add_card_inter C D; omega)
  have h₄ : F ∩ D = D.erase x := by
    exact eq_of_subset_of_card_le (by grind)
      (by have := card_sdiff_add_card_inter F D; omega)
  exact ⟨h₃ ▸ inter_subset_left,h₄ ▸ inter_subset_left⟩

private theorem no_shared (h : Tiles V E 0 t) (hd : #D = 3)
    (ha : A ⊆ D ∪ V) (hb : B ⊆ D ∪ V) (hc : C ⊆ D ∪ V) (hf : F ⊆ D ∪ V)
    (na : #A = 3) (nb : #B = 3) (nc : #C = 3) (nf : #F = 3)
    (bad : ¬Good V E t D A B C F) : Disjoint (A ∩ D) (B ∩ D) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
  obtain ⟨hxB,_⟩ := mem_inter.mp hy
  obtain ⟨hC,hF⟩ := shared_aux h hd hc hf nc nf hxD hxA hxB bad
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp
    (show #(D.erase x) = 2 by have := card_erase_add_one hxD; omega)
  have hy : y ∈ D.erase x := by rw [he]; simp
  have hz : z ∈ D.erase x := by rw [he]; simp
  have hz' : z ∈ D.erase y := mem_erase.mpr ⟨Ne.symm hyz,(mem_erase.mp hz).2⟩
  obtain ⟨hA,hB⟩ := shared_aux h hd ha hb na nb (mem_erase.mp hy).2 (hC hy) (hF hy)
    (fun g => bad g.rev)
  obtain ⟨T,ht⟩ := (h.options le_rfl (by omega)).any
  exact (bad ⟨_,z,ht,(mem_erase.mp hz).2,⟨_,mem_insert_self ..,hA hz'⟩,
    ⟨_,mem_insert_self ..,hB hz'⟩,⟨_,mem_insert_self ..,hC hz⟩,
    ⟨_,mem_insert_self ..,hF hz⟩⟩).elim


private theorem assigned (h : Tiles V E 0 t)
    (hb : B ⊆ D ∪ V) (hc : C ⊆ D ∪ V) (hf : F ⊆ D ∪ V)
    (had : 0 < #(A ∩ D)) (nb : 2 ≤ #(B \ D)) (nc : 2 ≤ #(C \ D))
    (nf : 2 ≤ #(F \ D)) (hu : 7 ≤ #(B \ D) + #(C \ D) + #(F \ D)) :
    Good V E t D A B C F := by
  obtain ⟨x,hx⟩ := card_pos.mp had
  obtain ⟨ha,hd⟩ := mem_inter.mp hx
  obtain ⟨T,ht,hB,hC,hF⟩ := h.three (by grind) (by grind) (by grind) nb nc nf hu
  exact ⟨_,x,ht,hd,⟨_,mem_insert_self ..,ha⟩,
    (hB.weaken sdiff_subset).mono (subset_insert _ _),
    (hC.weaken sdiff_subset).mono (subset_insert _ _),
    (hF.weaken sdiff_subset).mono (subset_insert _ _)⟩

theorem requests (h : Tiles V E 0 t) (hd : #D = 3) (_hs : Disjoint D V)
    (ha : A ⊆ D ∪ V) (hb : B ⊆ D ∪ V) (hc : C ⊆ D ∪ V) (hf : F ⊆ D ∪ V)
    (na : #A = 3) (nb : #B = 3) (nc : #C = 3) (nf : #F = 3)
    (had : Meets A D) :
    ∃ T d, Covers T E ∧ #T ≤ t ∧ T ⊆ V ∧ d ∈ D ∧ Meets (insert d T) A ∧
      Meets (insert d T) B ∧ Meets (insert d T) C ∧ Meets (insert d T) F := by
  suffices Good V E t D A B C F by
    obtain ⟨T,d,ht,hrest⟩ := this
    exact ⟨_,_,ht.2.1,ht.2.2,ht.1,hrest⟩
  by_contra bad
  have ab := no_shared h hd ha hb hc hf na nb nc nf bad
  have ac := no_shared h hd ha hc hb hf na nc nb nf (fun g => bad g.mid)
  have af := no_shared h hd ha hf hb hc na nf nb nc (fun g => bad g.mid.last)
  have bc := no_shared h hd hb hc ha hf nb nc na nf (fun g => bad g.mid.first)
  have bf := no_shared h hd hb hf ha hc nb nf na nc (fun g => bad g.mid.first.last)
  have cf := no_shared h hd hc hf ha hb nc nf na nb (fun g => bad g.rev)
  have dis := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨af,bf⟩,cf⟩
  have sub : A ∩ D ∪ B ∩ D ∪ C ∩ D ∪ F ∩ D ⊆ D := by grind
  have tot := card_le_card sub
  rw [card_union_of_disjoint dis,card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
    card_union_of_disjoint ab] at tot
  obtain ⟨x,hx,hx'⟩ := had
  have hv := card_pos.mpr (show (A ∩ D).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩)
  have a₁ := card_sdiff_add_card_inter A D
  have b₁ := card_sdiff_add_card_inter B D
  have c₁ := card_sdiff_add_card_inter C D
  have f₁ := card_sdiff_add_card_inter F D
  by_cases bb : #(B \ D) < 2
  · exact bad (assigned h ha hc hf (A := B) (by omega) (by omega)
      (by omega) (by omega) (by omega)).first
  by_cases cc : #(C \ D) < 2
  · exact bad (assigned h ha hb hf (A := C) (by omega) (by omega)
      (by omega) (by omega) (by omega)).first.mid
  by_cases ff : #(F \ D) < 2
  · exact bad (assigned h ha hb hc (A := F) (by omega) (by omega)
      (by omega) (by omega) (by omega)).first.mid.last
  exact bad (assigned h hb hc hf hv (by omega) (by omega) (by omega) (by omega))

end FourSets
