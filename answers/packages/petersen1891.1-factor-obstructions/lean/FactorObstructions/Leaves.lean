module

public import FactorObstructions.Tree

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

lemma membership_count (G : Graph V E) (e : E) :
    (∑ S ∈ G.blocks, if e ∈ G.cut S then 1 else 0 : ℕ) =
      if e ∈ G.bridges then 2 else 0 := by
  rw [sum_boole,Nat.cast_id]
  by_cases he : e ∈ G.bridges
  · have hn := bridge_iff.mp (mem_bridges.mp he)
    have hf : (G.blocks.filter fun S => e ∈ G.cut S) =
        {G.block (G.left e), G.block (G.right e)} := by
      ext S
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hs,hc⟩
        have hh := mem_cut.mp hc
        by_cases hl : G.left e ∈ S
        · exact .inl (blocks_eq hs hl)
        exact .inr (blocks_eq hs (not_not.mp fun hr => hh (iff_of_false hl hr)))
      rintro (rfl|rfl) <;> refine ⟨G.block_mem _,?_⟩ <;>
        simp [mem_cut,crosses,member_iff (G.block_mem _),hn,Ne.symm hn]
    rw [hf,card_pair hn,ite_eq_left he]
  have hf : (G.blocks.filter fun S => e ∈ G.cut S) = ∅ := by
    ext S
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => he (cut_bridge h.1 h.2)
  rw [hf,card_empty,ite_eq_right he]

lemma tree_volume (G : Graph V E) :
    (∑ S ∈ G.blocks, (G.cut S).card) = 2 * G.bridges.card := by
  have hh (S : Finset V) : (G.cut S).card =
      ∑ e, if e ∈ G.cut S then 1 else 0 := by simp [sum_ite_mem]
  simp only [hh]
  rw [sum_comm]
  simp only [membership_count,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_comm]

lemma positive_piece (gc : G.Connected) (hb : G.bridges.Nonempty) (hs : S ∈ G.blocks) :
    0 < (G.cut S).card := by
  by_contra! hn
  have he := gc _ (blocks_nonempty hs) (card_eq_zero.mp (by omega))
  obtain ⟨e,he'⟩ := hb
  have ht : ∀ v : V, G.block v = S := fun v => (member_iff hs).mp (he.symm ▸ mem_univ v)
  exact bridge_iff.mp (mem_bridges.mp he') ((ht _).trans (ht _).symm)

private lemma leaf_price {d c m : ℕ} (hd : 5 ≤ d) (hc : 0 < c) (hm : d * m ≤ c) :
    2 + (d-2) * m ≤ c + (if c = 1 then 1 else 0) ∧
    (2 + (d-2) * m = c + (if c = 1 then 1 else 0) ↔ c ≤ 2 ∨ c = d ∧ m = 1) := by
  have hprod : d * m = 2 * m + (d - 2) * m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (show 2 ≤ d by omega)]
  have ht := Nat.mul_le_mul_right m hd
  by_cases hz : m = 0
  · subst m
    simp only [mul_zero,add_zero]
    split <;> omega
  by_cases he : c = 1
  · simp only [he,↓reduceIte]
    omega
  rw [ite_eq_right he]
  by_cases hm' : m = 1
  · subst m
    simp only [mul_one,add_zero,eq_self,and_true] at *
    omega
  omega

variable {d : ℕ}

def ExtremalLeaves (G : Graph V E) (d : ℕ) := ∀ S ∈ G.blocks,
  (G.cut S).card ≤ 2 ∨ ((G.cut S).card = d ∧ (G.piece S).omissions = 1)

/-- Sharp leaf bound, including every equality case. -/
theorem leaf_bound (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 + (d-2) * G.omissions ≤ G.leaves.card ∧
      (2 + (d-2) * G.omissions = G.leaves.card ↔ G.ExtremalLeaves d) := by
  let L (S : Finset V) := 2 + (d-2) * (G.piece S).omissions
  let R (S : Finset V) := (G.cut S).card + (if (G.cut S).card = 1 then 1 else 0)
  have h (S) (hs : S ∈ G.blocks) := leaf_price hd (positive_piece gc hb hs)
    (local_loss gl gd (by omega) hs)
  have ht : ∀ S ∈ G.blocks, L S ≤ R S := fun S hs => (h S hs).1
  have he : (∑ S ∈ G.blocks, L S) = ∑ S ∈ G.blocks, R S ↔ G.ExtremalLeaves d := by
    rw [sum_eq_sum_iff_of_le ht]
    exact ⟨fun he S hs => (h S hs).2.mp (he S hs),fun hr S hs => (h S hs).2.mpr (hr S hs)⟩
  have hl := sum_le_sum ht
  obtain ⟨e,_⟩ := hb
  simp only [L,R,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    tree_size gc (G.left e),G.tree_volume,sum_boole,Nat.cast_id,← decompose gl] at he hl
  unfold leaves
  constructor
  · omega
  rw [← he]
  omega

end FactorObstructions.Graph
