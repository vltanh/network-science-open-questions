module

public import FactorObstructions.Order

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {d m : ℕ}

lemma order_step (gl : G.Loopless) (gd : G.RegularOn univ d) (hd : 5 ≤ d)
    (hm : G.MinLeaves m) :
    m * G.leaves.card + G.omissions ≤ Fintype.card V ∧
    (m * G.leaves.card + G.omissions = Fintype.card V ↔ G.MinimalOrder m) := by
  let f := fun S => m * (if (G.cut S).card = 1 then 1 else 0) + (G.piece S).omissions
  have hf (S) (hs : S ∈ G.blocks) : f S ≤ S.card := by
    exact le_trans (Nat.le_add_right _ _) (block_allowance gl gd hd hm S hs).1
  have he : (∑ S ∈ G.blocks, f S) = m * G.leaves.card + G.omissions := by
    simp only [f,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,leaves,← decompose gl]
  rw [← he,← G.block_size,sum_eq_sum_iff_of_le hf]
  refine ⟨sum_le_sum hf,?_⟩
  have hx (S) (hs : S ∈ G.blocks) : f S = S.card ↔
      if (G.cut S).card = 1 then S.card = m else S.card = 1 := by
    by_cases hc : (G.cut S).card = 1
    · simp [f,hc,leaf_loss gl gd hd hs hc,eq_comm]
    simp only [f,hc,↓reduceIte,mul_zero,zero_add]
    have hn := card_pos.mpr (blocks_nonempty hs)
    constructor
    · intro h
      by_contra ht
      have := covered_two gl gd hd hs (by omega)
      omega
    intro h
    exact (singleton_loss gl h).trans h.symm
  exact ⟨fun h S hs => (hx S hs).mp (h S hs),fun h S hs => (hx S hs).mpr (h S hs)⟩

theorem minimal_order (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m) :
    2 * m + (1 + m * (d-2)) * G.omissions = Fintype.card V ↔ G.MinimalOrder m := by
  have he : 2 * m + (1 + m * (d-2)) * G.omissions =
      m * (2 + (d-2) * G.omissions) + G.omissions := by ring
  rw [he]
  have hx := order_step gl gd hd hm
  constructor
  · intro ht
    apply hx.2.mp
    have h := Nat.mul_le_mul_left m (leaf_bound gl gc gd hd hb).1
    omega
  intro h
  have hn : G.innerCount = 0 := by
    unfold innerCount
    apply card_eq_zero.mpr
    ext S
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hs,hc,ht⟩
    have h' := h S hs
    rw [ite_eq_right hc] at h'
    omega
  rw [no_inner gl gc gd hd hb hn]
  exact hx.2.mpr h

theorem order_multi (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    6 + (3*d-5) * G.omissions ≤ Fintype.card V ∧
    (6 + (3*d-5) * G.omissions = Fintype.card V ↔ G.MinimalOrder 3) := by
  have hm : G.MinLeaves 3 := fun _ _ => leaf_min gl gd hd
  have he : 3 * d - 5 = 1 + 3 * (d-2) := by omega
  rw [he]
  exact ⟨order_bound gl gc gd hd hb hm,minimal_order gl gc gd hd hb hm⟩

theorem order_simple (gl : G.Loopless) (gp : G.NoParallel) (gc : G.Connected)
    (gd : G.RegularOn univ d) (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 * (d+2) + (d^2-3) * G.omissions ≤ Fintype.card V ∧
    (2 * (d+2) + (d^2-3) * G.omissions = Fintype.card V ↔ G.MinimalOrder (d+2)) := by
  have hm : G.MinLeaves (d+2) := fun _ _ => leaf_simple_min gl gp gd hd
  have he : d^2 - 3 = 1 + (d+2) * (d-2) := by
    have ht : d^2 = (d+2) * (d-2) + 4 := by
      rw [show d = (d-2)+2 by omega,Nat.add_sub_cancel]
      ring
    omega
  rw [he]
  exact ⟨order_bound gl gc gd hd hb hm,minimal_order gl gc gd hd hb hm⟩

theorem joint (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m)
    (hr : 2 + (d-2) * G.omissions < G.leaves.card) :
    m * G.leaves.card + G.omissions + 2 ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card ≤ (d-2) * Fintype.card V := by
  have hi : 0 < G.innerCount := Nat.pos_of_ne_zero
    (fun hn => hr.ne (no_inner gl gc gd hd hb hn))
  obtain ⟨h₁,h₂⟩ := allowances gl gc gd hd hb hm
  omega

end FactorObstructions.Graph
