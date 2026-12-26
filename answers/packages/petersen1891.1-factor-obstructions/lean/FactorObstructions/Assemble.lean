module

public import FactorObstructions.Piece

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

abbrev Selection (G : Graph V E) := ∀ S : Finset V, Finset ↥(G.inside S)

noncomputable def expandSet (G : Graph V E) (X : G.Selection) (S : Finset V) :=
  (X S).image Subtype.val

noncomputable def assemble (G : Graph V E) (X : G.Selection) : Finset E :=
  univ.filter fun e => e ∈ G.expandSet X (G.block (G.left e))

noncomputable def localSet (G : Graph V E) (M : Finset E) : G.Selection :=
  fun S => univ.filter fun e : G.inside S => e.val ∈ M

noncomputable def loadAt (G : Graph V E) (M : Finset E) (v : V) :=
  (M ∩ G.star v).card

omit [Fintype V] in
lemma loadAt_eq [DecidableEq E] (G : Graph V E) (M : Finset E) (v : V) :
    G.loadAt M v = (M ∩ G.star v).card := by
  unfold loadAt
  congr 1
  ext a
  simp

def Aligned (G : Graph V E) (M : Finset E) (X : G.Selection) :=
  ∀ S ∈ G.blocks, ∀ v : S, (M ∩ G.star v.val).card =
    (G.piece S).loadAt (X S) v

variable {X : G.Selection}

omit [Fintype V] in
lemma expand_degree (X : G.Selection) (v : S) :
    (G.expandSet X S ∩ G.star v.val).card = (G.piece S).loadAt (X S) v := by
  rw [loadAt_eq,expandSet,← lift_star,card_image_of_injective _ Subtype.val_injective]

omit [Fintype V] in
lemma expand_inside (X : G.Selection) : G.expandSet X S ⊆ G.inside S := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact a.property

lemma assembled (G : Graph V E) (X : G.Selection) : G.Aligned (G.assemble X) X := by
  intro S hs v
  rw [← expand_degree]
  congr 1
  ext e
  simp only [assemble,mem_inter,mem_filter,mem_univ,true_and,mem_star]
  constructor
  · rintro ⟨he,hv⟩
    have hh := mem_inside.mp (expand_inside X he)
    have hi : v.val ∈ G.block (G.left e) := by
      rcases hv with h|h
      · exact h ▸ hh.1
      exact h ▸ hh.2
    rw [block_eq hi,← blocks_eq hs v.property] at he
    exact ⟨he,hv⟩
  rintro ⟨he,hv⟩
  have hh := mem_inside.mp (expand_inside X he)
  rw [← blocks_eq hs hh.1]
  exact ⟨he,hv⟩

omit [Fintype V] in
lemma Packing.no_bridge (hm : G.Packing M) (gl : G.Loopless) (he : e ∈ M) :
    ¬G.IsBridge e := by
  rintro ⟨T,hT⟩
  have hh := hm.even_cut gl T
  rw [hT,inter_eq_right.mpr (singleton_subset_iff.mpr he),card_singleton] at hh
  norm_num at hh

lemma Packing.local (hm : G.Packing M) (gl : G.Loopless) : G.Aligned M (G.localSet M) := by
  intro S hs v
  rw [← expand_degree]
  congr 1
  ext e
  rw [mem_inter,mem_inter]
  constructor
  · rintro ⟨he,hv⟩
    have hh := not_not.mp (mt bridge_iff.mpr (hm.no_bridge gl he))
    have hl : G.block (G.left e) = S := by
      rcases mem_star.mp hv with h|h
      · rw [h, ← blocks_eq hs v.property]
      rw [hh,h,← blocks_eq hs v.property]
    have hi : e ∈ G.inside S := mem_inside.mpr
      ⟨(member_iff hs).mpr hl,(member_iff hs).mpr (hh.symm.trans hl)⟩
    exact ⟨mem_image.mpr ⟨⟨e,hi⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩,hv⟩
  rintro ⟨he,hv⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact ⟨(mem_filter.mp ha).2,hv⟩

lemma Aligned.packing (ha : G.Aligned M X) :
    G.Packing M ↔ ∀ S ∈ G.blocks, (G.piece S).Packing (X S) := by
  constructor
  · intro hm S hs v
    unfold Packing at hm
    change (G.piece S).loadAt (X S) v = 0 ∨ (G.piece S).loadAt (X S) v = 2
    rw [← ha S hs v]
    exact hm v.val
  intro h v
  let u : G.block v := ⟨v,G.block_self v⟩
  have hh := h _ (G.block_mem v) u
  change (G.piece (G.block v)).loadAt (X (G.block v)) u = 0 ∨ (G.piece (G.block v)).loadAt (X (G.block v)) u = 2 at hh
  rw [← ha _ (G.block_mem v) u] at hh
  exact hh

lemma Aligned.miss (ha : G.Aligned M X) :
    G.miss M = ∑ S ∈ G.blocks, (G.piece S).miss (X S) := by
  simp only [Graph.miss,card_filter]
  rw [← G.block_partition]
  refine sum_congr rfl fun S hs => ?_
  rw [← sum_coe_sort]
  exact sum_congr rfl fun v _ => by rw [ha _ hs v]; rfl

omit [Fintype V] in
lemma charged_piece {d : ℕ} (gl : G.Loopless) (gd : G.RegularOn univ d)
    (S : Finset V) : (G.piece S).deficit d = (G.cut S).card := by
  have h := gd.count gl S
  simp only [univ_inter] at h
  rw [deficit_eq (piece_loopless gl _),Fintype.card_coe,Fintype.card_coe]
  have he : (d : ℝ) * S.card = (G.cut S).card + 2 * ((G.inside S).card : ℝ) :=
    by exact_mod_cast h
  linarith

end FactorObstructions.Graph
