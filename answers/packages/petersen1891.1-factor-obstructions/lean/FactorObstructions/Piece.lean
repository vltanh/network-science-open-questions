module

public import FactorObstructions.ExtendCut

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def piece (G : Graph V E) (S : Finset V) : Graph ↥S ↥(G.inside S) where
  left e := ⟨G.left e, ((Finset.mem_filter.mp e.property).2).1⟩
  right e := ⟨G.right e, ((Finset.mem_filter.mp e.property).2).2⟩

omit [Fintype V] in
lemma piece_loopless (gl : G.Loopless) (S : Finset V) : (G.piece S).Loopless :=
  fun e hh => gl e.val (congrArg Subtype.val hh)

omit [Fintype V] in
lemma piece_hits (v : S) (e : G.inside S) :
    (G.piece S).hits v e ↔ G.hits v.val e.val := by
  simp [piece,hits,Subtype.ext_iff]

omit [Fintype V] in
lemma lift_star (M : Finset ↥(G.inside S)) (v : S) :
    (M ∩ (G.piece S).star v).image Subtype.val = M.image Subtype.val ∩ G.star v.val := by
  ext e
  simp only [mem_image,mem_inter,mem_star,piece_hits]
  constructor
  · rintro ⟨a,⟨ha,hh⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hh⟩
  rintro ⟨⟨a,ha,rfl⟩,hh⟩
  exact ⟨a,⟨ha,hh⟩,rfl⟩

omit [Fintype V] in
lemma image_piece : (univ : Finset ↥(G.inside S)).image Subtype.val = G.inside S := by
  ext e
  simp

omit [Fintype V] in
lemma piece_star (v : S) :
    ((G.piece S).star v).card = (G.inside S ∩ G.star v.val).card := by
  have h := lift_star (G := G) univ v
  rw [univ_inter,image_piece] at h
  rw [← h,card_image_of_injective _ Subtype.val_injective]

omit [Fintype V] in
lemma DegreeCap.piece {d : ℝ} (hd : G.DegreeCap d) (S : Finset V) :
    (G.piece S).DegreeCap d := by
  intro v
  rw [piece_star]
  exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (hd _)

lemma extend_piece_cut (hs : S ∈ G.blocks) (T : Finset ↥S) :
    ∃ U : Finset V, (∀ v : S, v.val ∈ U ↔ v ∈ T) ∧
      (G.cut U).card = ((G.piece S).cut T).card := by
  obtain ⟨U,hu,hc⟩ := cheapest hs (T.image Subtype.val)
  have ht (v : S) : v.val ∈ U ↔ v ∈ T := by
    rw [hu _ v.property]
    simp
  have hi : ((G.piece S).cut T).image Subtype.val = G.cut U := by
    ext e
    rw [mem_image]
    have he (a : G.inside S) : a ∈ (G.piece S).cut T ↔ a.val ∈ G.cut U := by
      simp only [mem_cut,crosses,← ht]
      rfl
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (he _).mp ha
    intro hm
    exact ⟨⟨e,hc hm⟩,(he _).mpr hm,rfl⟩
  exact ⟨U,ht,by rw [← hi,card_image_of_injective _ Subtype.val_injective]⟩

lemma uniform_piece (hs : S ∈ G.blocks) (T : Finset ↥S) (hc : ((G.piece S).cut T).card ≤ 1)
    (u v : S) : u ∈ T ↔ v ∈ T := by
  obtain ⟨U,hU,he⟩ := extend_piece_cut hs T
  rw [← hU u,← hU v]
  exact same_side hs u.property v.property (he ▸ hc)

lemma connected_piece (hs : S ∈ G.blocks) : (G.piece S).Connected := by
  rintro T ⟨u,hu⟩ hc
  ext v
  exact iff_of_true ((uniform_piece hs T (by simp [hc]) u v).mp hu) (mem_univ _)

lemma bridgeless_piece (hs : S ∈ G.blocks) : (G.piece S).Bridgeless := by
  intro T hc
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((G.piece S).cut T).card by omega)
  exact mem_cut.mp he (uniform_piece hs T hc.le _ _)

end FactorObstructions.Graph
