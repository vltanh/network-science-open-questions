module

public import FactorObstructions.LeafSize

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d : ℕ}

omit [Fintype V] in
lemma singleton_cut (gl : G.Loopless) (v : V) : G.cut {v} = G.star v := by
  ext e
  simp only [mem_cut,mem_star,hits,crosses,mem_singleton]
  by_cases h : G.left e = v
  · have hn : G.right e ≠ v := fun hh => gl e (h.trans hh.symm)
    simp [h,hn]
  simp [h]

lemma min_two (gl : G.Loopless) (gc : G.Connected) (gh : G.Bridgeless)
    (hn : 1 < Fintype.card V) (v : V) : 2 ≤ (G.star v).card := by
  by_contra! h
  rw [← singleton_cut gl] at h
  have h₁ := gh {v}
  have ht := gc {v} (singleton_nonempty _) (card_eq_zero.mp (by omega))
  have he := congrArg card ht
  rw [card_singleton,card_univ] at he
  omega

lemma edge_min (gl : G.Loopless) (gc : G.Connected) (gh : G.Bridgeless)
    (hn : 1 < Fintype.card V) : Fintype.card V ≤ Fintype.card E := by
  have hh := sum_le_sum (s := univ) fun v _ => min_two gl gc gh hn v
  have he := volume gl univ
  simp only [univ_inter,card_univ,sum_const,smul_eq_mul] at he hh
  omega

lemma boundary_size (gl : G.Loopless) (gd : G.RegularOn univ d)
    (hs : S ∈ G.blocks) (hn : 1 < S.card) :
    (G.cut S).card ≤ (d - 2) * S.card := by
  have hh := edge_min (piece_loopless gl S) (connected_piece hs) (bridgeless_piece hs)
    (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  have he := size_equation gl gd S
  rw [Nat.sub_mul,he]
  omega

omit [Fintype V] in
lemma Packing.two (m : G.Packing M) (hn : M.Nonempty) : 2 ≤ M.card := by
  obtain ⟨e,he⟩ := hn
  have hh : e ∈ M ∩ G.star (G.left e) :=
    mem_inter.mpr ⟨he,mem_star.mpr (.inl rfl)⟩
  have ht := card_pos.mpr ⟨e,hh⟩
  have he' := (m _).resolve_left ht.ne'
  exact he'.symm.le.trans (card_le_card inter_subset_left)

lemma covered_two (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hs : S ∈ G.blocks) (hn : 1 < S.card) :
    (G.piece S).omissions + 2 ≤ S.card := by
  have hh := boundary_size gl gd hs hn
  have ht := local_loss gl gd (by omega) hs
  have he : d * S.card = 2 * S.card + (d-2) * S.card := by
    rw [← add_mul,Nat.add_sub_of_le (show 2 ≤ d by omega)]
  have hl : (G.piece S).omissions < S.card := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  obtain ⟨M,hm,hb⟩ := (G.piece S).best
  have ha := hm.size (piece_loopless gl S)
  rw [Fintype.card_coe] at ha
  have := hm.two (card_pos.mp (by omega))
  omega

omit [Fintype V] in
lemma singleton_loss (gl : G.Loopless) (hs : S.card = 1) :
    (G.piece S).omissions = 1 := by
  obtain ⟨M,hm,hb⟩ := (G.piece S).best
  have ha := hm.size (piece_loopless gl S)
  rw [Fintype.card_coe,hs] at ha
  rcases M.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,zero_add] at ha
    rw [he] at hb
    exact hb.symm.trans ha
  have := hm.two he
  omega

end FactorObstructions.Graph
