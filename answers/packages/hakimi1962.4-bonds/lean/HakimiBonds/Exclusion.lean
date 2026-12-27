module

public import HakimiBonds.Shores

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

def IsolatedIn (A : Adj) (S : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, A x y = 0

theorem cut_isolated_inside (ha : Undirected A) (hi : IsolatedIn A S x) :
    cut A V {x} ⊆ cut A V S := by
  intro p hp
  obtain ⟨hk,hh⟩ := mem_cut.mp hp
  have hw := (mem_support.mp hk).2.2.2
  apply mem_cut.mpr
  refine ⟨hk,?_⟩
  have := hi.1
  have h := hi.2
  have hs := ha.symm p.1 p.2
  simp only [cross,mem_singleton] at hh ⊢
  grind

theorem cut_forget (h : cut A V {x} = ∅) (S : Finset ℕ) :
    cut A V (S.erase x) = cut A V S := by
  ext p
  have he : p ∉ cut A V {x} := by simp [h]
  simp only [mem_cut,cross,mem_erase,mem_singleton,ne_eq] at he ⊢
  grind [mem_support]

/-- Use a smallest preimage of a bond. The ambient graph can be disconnected. -/
theorem smallest_shore (ha : Undirected A) (hC : C ∈ bonds A V) :
    ∃ S ∈ proper V, cut A V S = C ∧ 2*S.card ≤ V.card ∧
       (2 ≤ S.card → ∀ x, ¬ IsolatedIn A S x) := by
  obtain ⟨hc,hp,hm⟩ := mem_bonds.mp hC
  obtain ⟨U,hu,rfl⟩ := mem_cuts.mp hc
  let F := V.powerset.filter (fun S => cut A V S = cut A V U)
  obtain ⟨S,hS,hn⟩ := F.exists_min_image card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu,rfl⟩⟩
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  have he := (mem_filter.mp hS).2
  refine ⟨S,proper_of_cut hs (show (cut A V S).Nonempty by rwa [he]),he,?_,?_⟩
  · have hle := hn (V \ S) (mem_filter.mpr
      ⟨mem_powerset.mpr sdiff_subset,(cut_compl ..).trans he⟩)
    rw [card_sdiff_of_subset hs] at hle
    have := card_le_card hs
    omega
  intro h2 x hi
  by_cases h' : (cut A V {x}).Nonempty
  · have hj := cut_isolated_inside (V:=V) ha hi
    rw [he] at hj
    have ht := hm _ (cut_any ..) h' hj
    have hle := hn {x} (mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr (hs hi.1)),ht⟩)
    simp at hle
    omega
  have hle := hn (S.erase x) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans hs),
      (cut_forget (not_nonempty_iff_eq_empty.mp h') S).trans he⟩)
  exact (card_erase_lt_of_mem hi.1).not_ge hle

theorem exclusion (ha : Undirected A) (hv : V.Nonempty) (F : Finset (Finset ℕ))
    (hf : ∀ S ∈ F, S ⊆ V ∧ 2 ≤ S.card ∧ 2*S.card < V.card ∧ ∃ x, IsolatedIn A S x) :
    2*(beta A V + F.card) + 2 ≤ 2^V.card := by
  let G := F.image (fun S => V \ S)
  have hg : ∀ T ∈ G, ∃ S ∈ F, V \ S = T := fun _ h => mem_image.mp h
  have hdiff : ∀ S ∈ F, (V \ S).card = V.card-S.card :=
    fun S hs => card_sdiff_of_subset (hf S hs).1
  have hdis : Disjoint F G := by
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨T,hT,rfl⟩ := hg _ ht
    have := (hf _ hs).2.2.1
    have := (hf _ hT).2.2.1
    have := hdiff T hT
    omega
  have hcard : G.card = F.card := by
    apply card_image_of_injOn
    intro S hs T ht he
    change V \ S = V \ T at he
    have h1 := (hf S hs).1
    have h2 := (hf T ht).1
    ext z
    have hz : z ∈ V \ S ↔ z ∈ V \ T := by rw [he]
    simp only [mem_sdiff] at hz
    grind
  have hsub : F ∪ G ⊆ proper V := by
    intro S hS
    apply mem_sdiff.mpr
    simp only [mem_powerset,mem_insert,mem_singleton]
    rcases mem_union.mp hS with h|h
    · have ⟨hu,hl,hh,_⟩ := hf S h
      refine ⟨hu,?_⟩
      rintro (rfl|rfl) <;> simp at *
      omega
    obtain ⟨T,hT,rfl⟩ := hg _ h
    have ⟨_,hl,hh,_⟩ := hf T hT
    have := hdiff T hT
    refine ⟨sdiff_subset,?_⟩
    intro hj
    rcases hj with hj|hj
    · rw [hj,card_empty] at this
      omega
    rw [hj] at this
    omega
  have hx : 2 * beta A V ≤ (proper V \ (F ∪ G)).card := by
    apply count_from_shores hv
    intro C hC
    obtain ⟨S,hs,rfl,hl,he⟩ := smallest_shore ha hC
    have hu := mem_powerset.mp (mem_sdiff.mp hs).1
    have hh := card_sdiff_of_subset hu
    have hS : S ∉ F := by
      intro h
      obtain ⟨x,hx⟩ := (hf S h).2.2.2
      exact he (hf S h).2.1 x hx
    have ht : S ∉ G := by
      intro h
      obtain ⟨T,hT,hT'⟩ := hg _ h
      have := (hf T hT).2.2.1
      have hj := hdiff T hT
      rw [hT'] at hj
      omega
    have hT : V \ S ∉ F := fun h => by have := (hf _ h).2.2.1;omega
    have hd : V \ S ∉ G := by
      intro h
      obtain ⟨T,hT,hT'⟩ := hg _ h
      have hh' : T = S := by
        have hv' := (hf T hT).1
        ext z
        have hz : z ∈ V \ T ↔ z ∈ V \ S := by rw [hT']
        simp only [mem_sdiff] at hz
        grind
      exact hS (hh' ▸ hT)
    have hp : (cut A V (V \ S)).Nonempty := by
      rw [cut_compl]
      exact (mem_bonds.mp hC).2.1
    exact ⟨S,mem_sdiff.mpr ⟨hs,by simp [hS,ht]⟩,rfl,
      mem_sdiff.mpr ⟨proper_of_cut sdiff_subset hp,by simp [hT,hd]⟩⟩
  rw [card_sdiff_of_subset hsub,card_union_of_disjoint hdis,hcard] at hx
  have hy := card_le_card hsub
  rw [card_union_of_disjoint hdis,hcard] at hy
  have := card_proper hv
  omega

end HakimiBonds
