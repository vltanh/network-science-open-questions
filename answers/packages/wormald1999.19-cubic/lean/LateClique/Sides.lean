module

public import LateClique.SmallCut

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V U : Type} [Fintype V] [Fintype U] {d k n m j i : ℕ}
    {S T : Finset V} {G : Graph V} {f g : Graph V → ℝ}

lemma short_cut (hs : Simple G) (hg : disconnected G) :
    ∃ S : Finset V, S.Nonempty ∧ 2*#S ≤ Fintype.card V ∧ separated G S := by
  obtain ⟨S,hS,⟨v,hv⟩,h⟩ := hg
  by_cases h₁ : 2*#S ≤ Fintype.card V
  · exact ⟨S,hS,h₁,h⟩
  exact ⟨Sᶜ,⟨v,mem_compl.mpr hv⟩,by rw [card_compl]; omega,separated_compl hs h⟩

lemma smallFinish.disconnected (h : smallFinish d S G) (hl : 0 < #S)
    (hu : #S < Fintype.card V) : LateClique.disconnected G := by
  have hn : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨v,hv⟩ := hn
  exact ⟨S,card_pos.mp hl,⟨v,mem_compl.mp hv⟩,h.1⟩

omit [Fintype V] in
lemma separated_union [DecidableEq V] (h : separated G S) (g : separated G T) :
    separated G (S ∪ T) := by
  intro x hx y hy he
  rcases mem_union.mp hx with hx|hx
  · exact h x hx y (fun h' => hy (mem_union.mpr (Or.inl h'))) he
  exact g x hx y (fun h' => hy (mem_union.mpr (Or.inr h'))) he

lemma proper_side (hs : Simple G) (h : separated G S) (hn : S.Nonempty)
    (hg : ¬onePiece G S) :
    ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ 2*#T ≤ Fintype.card V ∧ separated G T := by
  have hh : ¬∀ T : Finset V, T.Nonempty → T ⊂ S →
      ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ G x y := fun hv => hg ⟨hn,hv⟩
  push Not at hh
  obtain ⟨T,hT,ht,hc⟩ := hh
  by_cases hl : 2*#T ≤ Fintype.card V
  · refine ⟨T,ht.1,hT,hl,?_⟩
    intro x hx y hy
    by_cases hy' : y ∈ S
    · exact hc x hx y hy' hy
    exact h x (ht.1 hx) y hy'
  refine ⟨S \ T,sdiff_subset,sdiff_nonempty.mpr ht.2,?_,?_⟩
  · have := card_le_univ S
    rw [card_sdiff_of_subset ht.1]
    omega
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have hy' : y ∈ S := by by_contra hn; exact h x hx y hn he
  have hy'' : y ∈ T := by by_contra hn; exact hy (mem_sdiff.mpr ⟨hy',hn⟩)
  exact hc y hy'' x hx hx' (hs.2 _ _ he)

lemma distinct_cliques [DecidableEq V] (hs : smallFinish d S G) (ht : smallFinish d T G)
    (he : #S = #T) (hne : S ≠ T) : Disjoint S T := by
  refine disjoint_left.mpr ?_
  intro x hx hx'
  apply hne
  refine eq_of_subset_of_card_le ?_ he.ge
  intro y hy
  by_contra hy'
  exact ht.1 x hx' y hy' (hs.2.1 _ hx _ hy (by rintro rfl; contradiction))

end LateClique
