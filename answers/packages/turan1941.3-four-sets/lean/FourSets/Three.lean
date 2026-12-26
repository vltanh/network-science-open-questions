module

public import FourSets.Tiles

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

def Three (V : Pts) (E : Fam) (t : ℕ) (A B F : Pts) : Prop :=
  ∃ T, Pick V E t T ∧ Meets T A ∧ Meets T B ∧ Meets T F

theorem Three.swap (h : Three V E t A B F) : Three V E t B A F := by
  obtain ⟨T,hp,ha,hb,hf⟩ := h
  exact ⟨T,hp,hb,ha,hf⟩

theorem Three.last (h : Three V E t A B F) : Three V E t A F B := by
  obtain ⟨T,hp,ha,hb,hf⟩ := h
  exact ⟨T,hp,ha,hf,hb⟩

private theorem meet_common (c : Tri) (ha : A ⊆ c.base) (hf : F ⊆ c.base)
    (nf : 2 ≤ #F) (hab : Meets A B) : Three c.base c.edges 2 A B F := by
  obtain ⟨x,hx,hy⟩ := hab
  obtain ⟨T,hp,h1,h2⟩ := (c.options le_rfl).pair
    (singleton_subset_iff.mpr (ha hx)) hf (by simp) (by omega) (by simp; omega)
  exact ⟨T,hp,h1.weaken (singleton_subset_iff.mpr hx),h1.weaken (singleton_subset_iff.mpr hy),h2⟩

private theorem in_triangle (c : Tri) (ha : A ⊆ c.base) (hb : B ⊆ c.base)
    (hf : F ⊆ c.base) (na : 2 ≤ #A) (nb : 2 ≤ #B) (nf : 2 ≤ #F)
    (hs : 7 ≤ #A + #B + #F) : Three c.base c.edges 2 A B F := by
  by_cases hd : Disjoint A B
  · by_cases he : Disjoint A F
    · by_cases hg : Disjoint B F
      · have h := card_le_card (union_subset (union_subset ha hb) hf)
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨he,hg⟩),
          card_union_of_disjoint hd,c.size] at h
        omega
      · exact (meet_common c hb ha na (not_disjoint_iff.mp hg)).last.swap
    · exact (meet_common c ha hb nb (not_disjoint_iff.mp he)).last
  · exact meet_common c ha hf nf (not_disjoint_iff.mp hd)

private theorem pair_forces (c : Tri) (o : Options V E t k)
    (hf : F ⊆ c.base ∪ V)
    (bad : ¬Three (c.base ∪ V) (c.edges ∪ E) (t+2) A B F)
    (h : Pairable c.base c.edges 2 A B) : F ⊆ c.base := by
  intro x hx
  by_contra he
  obtain ⟨T,hp,h1,h2⟩ := h
  obtain ⟨S,hs,hm⟩ := o.atPoint ((mem_union.mp (hf hx)).resolve_left he)
  exact bad ⟨_,by rw [Nat.add_comm]; exact hp.join hs,h1.left,h2.left,
    x,mem_union_right _ hm,hx⟩

private theorem pair_large (c : Tri) (ha : A ⊆ c.base) (na : 2 ≤ #A)
    (hb : Meets c.base B) : Pairable c.base c.edges 2 B A := by
  obtain ⟨x,hx,hy⟩ := hb
  obtain ⟨T,hp,h1,h2⟩ := (c.options le_rfl).pair
    (singleton_subset_iff.mpr hx) ha (by simp) (by omega) (by simp; omega)
  exact ⟨T,hp,h1.weaken (singleton_subset_iff.mpr hy),h2⟩

private theorem no_pair (c : Tri) (o : Options V E t k)
    (ha : A ⊆ c.base ∪ V) (hb : B ⊆ c.base ∪ V) (hf : F ⊆ c.base ∪ V)
    (na : 2 ≤ #A) (nb : 2 ≤ #B) (nf : 2 ≤ #F) (hs : 7 ≤ #A + #B + #F)
    (bad : ¬Three (c.base ∪ V) (c.edges ∪ E) (t+2) A B F) :
    ¬Pairable c.base c.edges 2 A B := by
  intro h
  have hf' := pair_forces c o hf bad h
  obtain ⟨T,hp,h1,h2⟩ := h
  have hb' := pair_forces c o hb (fun h => bad h.last)
    (pair_large c hf' nf (h1.mono hp.1))
  have ha' := pair_forces c o ha (fun h => bad h.last.swap)
    (pair_large c hf' nf (h2.mono hp.1))
  obtain ⟨S,hh,h3,h4,h5⟩ := in_triangle c ha' hb' hf' na nb nf hs
  obtain ⟨W,hw⟩ := o.any
  exact bad ⟨_,by rw [Nat.add_comm]; exact hh.join hw,h3.left,h4.left,h5.left⟩

private theorem lose_at_most_one (c : Tri) (hx : x ∈ A)
    (hd : x ∈ D) (hn : #D ≤ 2)
    (hg : ∀ y ∈ D, ∀ z ∈ c.base, y = z ∨ z ∉ D →
      ∃ T, Pick c.base c.edges 2 T ∧ y ∈ T ∧ z ∈ T)
    (bad : ¬Pairable c.base c.edges 2 A B) :
    B ∩ c.base ⊆ D.erase x ∧ #(B ∩ c.base) ≤ 1 := by
  have hs : B ∩ c.base ⊆ D.erase x := by
    intro y hy
    obtain ⟨hy,hc⟩ := mem_inter.mp hy
    by_contra he
    have h : x = y ∨ y ∉ D := by simp only [mem_erase] at he; grind
    obtain ⟨T,ht,h₁,h₂⟩ := hg _ hd _ hc h
    exact bad ⟨T,ht,⟨_,h₁,hx⟩,⟨_,h₂,hy⟩⟩
  exact ⟨hs,(card_le_card hs).trans (by have := card_erase_add_one hd; omega)⟩

theorem split_three (c : Tri) (o : Options V E t k)
    (ha : A ⊆ c.base ∪ V) (hb : B ⊆ c.base ∪ V) (hf : F ⊆ c.base ∪ V)
    (na : 2 ≤ #A) (nb : 2 ≤ #B) (nf : 2 ≤ #F) (hs : 7 ≤ #A + #B + #F)
    (hbf : k+2 ≤ #B + #F) (hax : Meets A c.base) :
    Three (c.base ∪ V) (c.edges ∪ E) (t+2) A B F := by
  by_contra bad
  have nab := no_pair c o ha hb hf na nb nf hs bad
  have naf := no_pair c o ha hf hb na nf nb (by omega) (fun h => bad h.last)
  have nbf := no_pair c o hb hf ha nb nf na (by omega) (fun h => bad h.last.swap)
  obtain ⟨x,hx,hc⟩ := hax
  obtain ⟨D,hd,_,hn,hg⟩ := (c.options le_rfl).group x hc
  obtain ⟨hb₁,hb₂⟩ := lose_at_most_one c hx hd hn hg nab
  obtain ⟨hf₁,hf₂⟩ := lose_at_most_one c hx hd hn hg naf
  have hd' : Disjoint (B ∩ c.base) (F ∩ c.base) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨T,ht,hm⟩ := (c.options le_rfl).atPoint (mem_inter.mp hy).2
    exact nbf ⟨T,ht,⟨_,hm,(mem_inter.mp hy).1⟩,⟨_,hm,(mem_inter.mp hz).1⟩⟩
  have hu := card_le_card (union_subset hb₁ hf₁)
  rw [card_union_of_disjoint hd'] at hu
  have he := card_erase_add_one hd
  have eb := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := B) (s₂ := c.base))
  have ef := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := F) (s₂ := c.base))
  have hsb : B \ (B ∩ c.base) ⊆ V := by grind
  have hsf : F \ (F ∩ c.base) ⊆ V := by grind
  obtain ⟨S,hp,h1,h2⟩ := o.pair hsb hsf (by omega) (by omega) (by omega)
  obtain ⟨T,hq,hm⟩ := (c.options le_rfl).atPoint hc
  exact bad ⟨_,by rw [Nat.add_comm]; exact hq.join hp,⟨x,mem_union_left _ hm,hx⟩,
    (h1.weaken sdiff_subset).right,(h2.weaken sdiff_subset).right⟩


theorem Tiles.three (h : Tiles V E 0 t)
    (ha : A ⊆ V) (hb : B ⊆ V) (hf : F ⊆ V)
    (na : 2 ≤ #A) (nb : 2 ≤ #B) (nf : 2 ≤ #F) (hs : 7 ≤ #A + #B + #F) :
    Three V E t A B F := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨c,W,G,u,hc,_,rfl,rfl,ht,rfl⟩ := h.triangle_out (ha hx)
  exact split_three c (ht.options le_rfl (by omega)) ha hb hf na nb nf hs (by omega)
    ⟨x,hx,hc⟩

theorem Tiles.three_blocks (h : Tiles V E 0 t) (hD : #D = 4) (hX : #X = 4)
    (ha : A ⊆ D ∪ (X ∪ V)) (hb : B ⊆ D ∪ (X ∪ V)) (hf : F ⊆ D ∪ (X ∪ V))
    (na : #A = 3) (nb : #B = 3) (nf : #F = 3) (hm : Meets A V) :
    Three (D ∪ (X ∪ V)) (insert D (insert X E)) (t+2) A B F := by
  obtain ⟨x,hx,hv⟩ := hm
  obtain ⟨c,W,G,u,hc,_,rfl,rfl,ht,rfl⟩ := h.triangle_out hv
  have o := (block_options hD le_rfl).join
    ((block_options hX le_rfl).join (ht.options (by decide) (by omega)))
  have eq : D ∪ (X ∪ (c.base ∪ W)) = c.base ∪ (D ∪ (X ∪ W)) := by ac_rfl
  rw [eq] at ha hb hf ⊢
  rw [show insert D (insert X (c.edges ∪ G)) =
    c.edges ∪ ({D} ∪ ({X} ∪ G)) from by ext; simp; tauto,
    show u+2 = 1+(1+u) by omega]
  exact split_three c o ha hb hf (by omega) (by omega) (by omega)
    (by omega) (by omega) ⟨x,hx,hc⟩

end FourSets
