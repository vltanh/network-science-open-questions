module

public import PathCover.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

private lemma projected [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (a b : Box V → Finset V) (hm : 2 ≤ m) (hb : Bound G m)
    (ht : ∀ p ∈ S, Tight G m (a p, b p))
    (hi : ∀ p ∈ S, ∀ q ∈ S, Touch (a p, b p) (a q, b q) → p = q) :
    #S ≤ #(S.biUnion a) := by
  let R (x : V) := univ.filter fun y => x ≠ y ∧ ¬ G x y
  have row (x : V) : #(R x) ≤ m-1 := by
    by_cases h : (R x).Nonempty
    · have t := hb ({x}, R x) ⟨singleton_nonempty x, h, by
        intro z hz w hw
        obtain rfl := mem_singleton.mp hz
        exact (mem_filter.mp hw).2⟩
      simp only [spanOf, card_singleton] at t
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  have dj : (↑S : Set (Box V)).PairwiseDisjoint (fun p => a p ×ˢ b p) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro xy hp' hq'
    obtain ⟨hx,hy⟩ := mem_product.mp hp'
    obtain ⟨hu,hv⟩ := mem_product.mp hq'
    exact ne (hi p hp q hq ⟨⟨xy.1,mem_inter.mpr ⟨hx,hu⟩⟩,⟨xy.2,mem_inter.mpr ⟨hy,hv⟩⟩⟩)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m-1 by omega)
  calc
    #S * (m-1) = ∑ _ ∈ S, (m-1) := by simp
    _ ≤ ∑ p ∈ S, #(a p ×ˢ b p) := by
      refine sum_le_sum fun p hp => ?_
      rw [card_product]
      obtain ⟨⟨ha,hd,_⟩,he⟩ := ht p hp
      change (a p).Nonempty at ha
      change (b p).Nonempty at hd
      change #(a p) + #(b p) = m at he
      have hx := card_pos.mpr ha
      have hy := card_pos.mpr hd
      have hp' : 1 ≤ #(a p) * #(b p) := Nat.mul_pos hx hy
      have hk : #(a p) + #(b p) ≤ #(a p) * #(b p) + 1 := by nlinarith
      omega
    _ = #(S.biUnion fun p => a p ×ˢ b p) := (card_biUnion dj).symm
    _ ≤ #((S.biUnion a).biUnion fun x => ({x} : Finset V) ×ˢ R x) := by
      apply card_le_card
      intro z hz
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_biUnion.mpr ⟨z.1,mem_biUnion.mpr ⟨p,hp,hx⟩,
        mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr
          ⟨mem_univ _,(ht p hp).1.2.2 z.1 hx z.2 hy⟩⟩⟩
    _ ≤ ∑ x ∈ S.biUnion a, #(({x} : Finset V) ×ˢ R x) := card_biUnion_le
    _ ≤ ∑ _ ∈ S.biUnion a, (m-1) := by
      refine sum_le_sum fun x _ => ?_
      simpa using row x
    _ = #(S.biUnion a) * (m-1) := by simp

lemma reverseGap {G : Arc V} {p : Box V} (h : Gap G p) :
    Gap (fun x y => G y x) (p.2,p.1) := by
  refine ⟨h.2.1,h.1,?_⟩
  intro x hx y hy
  obtain ⟨hn,hg⟩ := h.2.2 y hy x hx
  exact ⟨Ne.symm hn,hg⟩

/-- Disjoint tight rectangles occupy enough rows and columns. See `lem:projections`. -/
theorem projections (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hm : 2 ≤ m) (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p)
    (hi : ∀ p ∈ S, ∀ q ∈ S, Touch p q → p = q) :
    #S ≤ #(S.biUnion Prod.fst) ∧ #S ≤ #(S.biUnion Prod.snd) := by
  refine ⟨projected G m S Prod.fst Prod.snd hm hb ht hi,?_⟩
  refine projected (fun x y => G y x) m S Prod.snd Prod.fst hm ?_ ?_ ?_
  · intro p hp
    have h := hb _ (reverseGap hp)
    simpa only [spanOf, add_comm] using h
  · intro p hp
    exact ⟨reverseGap (ht p hp).1,(Nat.add_comm _ _).trans (ht p hp).2⟩
  · intro p hp q hq h
    exact hi p hp q hq ⟨h.2,h.1⟩

end PathCover
