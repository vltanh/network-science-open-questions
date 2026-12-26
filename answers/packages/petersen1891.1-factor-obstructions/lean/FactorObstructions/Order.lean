module

public import FactorObstructions.InnerSize

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def inner (G : Graph V E) (S : Finset V) := (G.cut S).card ≠ 1 ∧ 1 < S.card

noncomputable def innerCount (G : Graph V E) := (G.blocks.filter G.inner).card

def MinLeaves (G : Graph V E) (m : ℕ) := ∀ S ∈ G.blocks, (G.cut S).card = 1 → m ≤ S.card

def MinimalOrder (G : Graph V E) (m : ℕ) :=
  ∀ S ∈ G.blocks, if (G.cut S).card = 1 then S.card = m else S.card = 1

variable {d m : ℕ}

lemma leaf_loss (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hs : S ∈ G.blocks) (hc : (G.cut S).card = 1) : (G.piece S).omissions = 0 := by
  have ht := local_loss gl gd (by omega) hs
  by_contra hn
  have := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hn)
  omega

lemma block_size (G : Graph V E) : (∑ S ∈ G.blocks, S.card) = Fintype.card V := by
  simpa using G.block_partition (fun _ => 1)

lemma block_allowance (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hm : G.MinLeaves m) (S : Finset V) (hs : S ∈ G.blocks) :
    m * (if (G.cut S).card = 1 then 1 else 0) + (G.piece S).omissions +
      2 * (if G.inner S then 1 else 0) ≤ S.card ∧
    (G.cut S).card + (1 + (d-2) * m) * (if (G.cut S).card = 1 then 1 else 0) +
      2 * (if G.inner S then 1 else 0) ≤ 2 + (d-2) * S.card := by
  by_cases hc : (G.cut S).card = 1
  · have hx := hm S hs hc
    have hv := Nat.mul_le_mul_left (d-2) hx
    simp only [inner,hc,leaf_loss gl gd hd hs hc,ne_eq,not_true_eq_false,
      false_and,↓reduceIte,mul_one,mul_zero,add_zero]
    omega
  by_cases hn : 1 < S.card
  · have hx := covered_two gl gd hd hs hn
    have hv := boundary_size gl gd hs hn
    simp only [inner,hc,hn,ne_eq,not_false_eq_true,true_and,↓reduceIte,
      mul_one,mul_zero,zero_add,add_zero]
    omega
  have hv := card_pos.mpr (blocks_nonempty hs)
  have he : S.card = 1 := by omega
  have h₁ : d ≠ 1 := by omega
  simp [inner,h₁,singleton_size gl gd he,singleton_loss gl he,he]
  omega

theorem allowances (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m) :
    m * G.leaves.card + G.omissions + 2 * G.innerCount ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card + 2 * G.innerCount ≤ 2 + (d-2) * Fintype.card V := by
  have h₁ := sum_le_sum fun S hs => (block_allowance gl gd hd hm S hs).1
  have h₂ := sum_le_sum fun S hs => (block_allowance gl gd hd hm S hs).2
  obtain ⟨e,_⟩ := hb
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    tree_size gc (G.left e),G.tree_volume,G.block_size,sum_boole,Nat.cast_id,
    ← decompose gl] at h₁ h₂
  unfold leaves innerCount
  refine ⟨h₁,?_⟩
  change (1 + (d-2)*m) * (G.blocks.filter fun S => (G.cut S).card = 1).card +
    2 * (G.blocks.filter fun S => G.inner S).card ≤ _
  omega

lemma no_inner (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hi : G.innerCount = 0) :
    2 + (d-2) * G.omissions = G.leaves.card := by
  apply (leaf_bound gl gc gd hd hb).2.mpr
  intro S hs
  by_cases hc : (G.cut S).card = 1
  · exact .inl (by omega)
  have hn := card_pos.mpr (blocks_nonempty hs)
  have hv : ¬1 < S.card := by
    intro h
    have ht : G.inner S := ⟨hc,h⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨S,mem_filter.mpr ⟨hs,ht⟩⟩)) hi
  have he : S.card = 1 := by omega
  exact .inr ⟨singleton_size gl gd he,singleton_loss gl he⟩

theorem order_bound (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m) :
    2 * m + (1 + m * (d-2)) * G.omissions ≤ Fintype.card V := by
  have h := Nat.mul_le_mul_left m (leaf_bound gl gc gd hd hb).1
  have hh := (allowances gl gc gd hd hb hm).1
  rw [add_mul,one_mul,mul_assoc,mul_comm 2]
  rw [mul_add] at h
  omega

end FactorObstructions.Graph
