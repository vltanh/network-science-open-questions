module

public import HakimiBonds.Reserve

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

/-- The vertex x, outside V, has no possible neighbour there except y. -/
def Pendant (A : Adj) (V : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ z ∈ V, 0 < A x z → z=y

theorem pendant_cut (h : Undirected A) (hx : x ∉ V) (hp : Pendant A V x y)
    (S : Finset ℕ) :
    cut A (insert x V) S = cut A V S ∪
      if cross S (x,y) then cut A (insert x V) {x} else ∅ := by
  ext ⟨i,j⟩
  by_cases hi : i=x
  · subst i
    by_cases hj : j ∈ V ∧ 0 < A x j
    · obtain rfl := hp _ hj.1 hj.2
      have hne : j ≠ x := fun he => hx (he ▸ hj.1)
      split <;> simp_all [cross,mem_support,mem_cut]
    split <;> simp only [mem_cut,mem_support,mem_insert,mem_union,notMem_empty]
      <;> grind
  by_cases hj : j=x
  · subst j
    by_cases hi' : i ∈ V ∧ 0 < A i x
    · obtain rfl := hp _ hi'.1 ((h.symm _ _) ▸ hi'.2)
      split <;> simp only [cross,mem_cut,mem_support,mem_union,mem_insert,mem_singleton,
        notMem_empty] at * <;> grind
    split <;> simp only [mem_cut,mem_support,mem_insert,mem_union,notMem_empty]
      <;> grind
  split <;> simp [hi,hj,cross]

theorem cuts_pendant (h : Undirected A) (hx : x ∉ V) (hp : Pendant A V x y) :
    cuts A V ⊆ cuts A (insert x V) := by
  intro C hc
  obtain ⟨S,hs,rfl⟩ := mem_cuts.mp hc
  have hx' : x ∉ S := fun he => hx (hs he)
  by_cases hy : y ∈ S
  · have he : cut A (insert x V) (insert x S) = cut A V S := by
      rw [pendant_cut h hx hp,ite_eq_right (by simp [cross,hy]),union_empty,
        ← cut_int A V (insert x S)]
      have hu : insert x S ∩ V = S := by
        ext z
        simp only [mem_inter,mem_insert]
        grind
      rw [hu]
    exact mem_cuts.mpr ⟨_,insert_subset_insert x hs,he⟩
  have he := cut_any A (insert x V) S
  rwa [pendant_cut h hx hp,ite_eq_right (by simp [cross,hx',hy]),union_empty] at he

theorem bonds_pendant (h : Undirected A) (hx : x ∉ V) (hp : Pendant A V x y) :
    bonds A (insert x V) ⊆ insert (cut A (insert x V) {x}) (bonds A V) := by
  intro C hC
  obtain ⟨hc,hn,hm⟩ := mem_bonds.mp hC
  obtain ⟨S,hs,rfl⟩ := mem_cuts.mp hc
  by_cases hle : cut A (insert x V) {x} ⊆ cut A (insert x V) S ∧
    (cut A (insert x V) {x}).Nonempty
  · exact mem_insert.mpr (.inl (hm _ (cut_any ..) hle.2 hle.1).symm)
  apply mem_insert.mpr
  right
  refine mem_bonds.mpr ⟨?_,hn,fun D hd => hm D (cuts_pendant h hx hp hd)⟩
  have he : cut A (insert x V) S = cut A V S := by
    rw [pendant_cut h hx hp]
    split
    · rename_i h'
      rw [not_nonempty_iff_eq_empty.mp (show ¬(cut A (insert x V) {x}).Nonempty from
        fun hs' => hle ⟨by rw [pendant_cut h hx hp S,ite_eq_left h']; exact subset_union_right,hs'⟩),
        union_empty]
    exact union_empty _
  rw [he]
  exact cut_any ..

theorem beta_pendant (h : Undirected A) (hx : x ∉ V) (hp : Pendant A V x y) :
    beta A (insert x V) ≤ beta A V + 1 :=
  (card_le_card (bonds_pendant h hx hp)).trans (card_insert_le ..)

theorem beta_isolate (h : Undirected A) (hx : x ∉ V) (he : ∀ z ∈ V, A x z = 0) :
    beta A (insert x V) ≤ beta A V := by
  apply card_le_card
  intro C hC
  have hp : Pendant A V x x := fun z hz h' => by have := he z hz;omega
  rcases mem_insert.mp (bonds_pendant h hx hp hC) with rfl|hc
  · obtain ⟨⟨i,j⟩,hh⟩ := (mem_bonds.mp hC).2.1
    simp only [mem_cut,mem_support,mem_insert,cross,mem_singleton] at hh
    have hi := h.symm i j
    grind
  exact hc

theorem beta_restrict (h : V ⊆ U) :
    beta (restrict A U) V ≤ beta A V := by
  apply beta_mono
  intro p hp
  obtain ⟨hx,hy,he,hw⟩ := mem_support.mp hp
  simp [restrict,h hx,h hy] at hw
  exact mem_support.mpr ⟨hx,hy,he,hw⟩

end HakimiBonds
