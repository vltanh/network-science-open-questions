module

public import DiameterThree.Subdivision

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

private lemma edgeSubset {V : Type} [Fintype V] (G H : SimpleGraph V) (h : G ≤ H) :
    G.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono h

lemma saturate {n D b : ℕ} (h : ConnectedWitness n D b) (hn : D < n) :
    ExactWitness n D b := by
  obtain ⟨V,inst,G,H,rfl,hd,hc,hg,he,hr⟩ := h
  by_cases m : ∃ v, G.degree v = D
  · exact ⟨V,inst,G,H,rfl,hd,m,hc,hg,he,hr⟩
  obtain ⟨o⟩ := hc.nonempty
  have t : G.neighborFinset o ⊆ univ.erase o := by
    exact fun v h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h).ne.symm,mem_univ _⟩
  obtain ⟨B,c,f,j⟩ := exists_subsuperset_card_eq t
    (show #(G.neighborFinset o) ≤ D by simpa using hd o)
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  let J := SimpleGraph.fromRel (fun x y => x = o ∧ y ∈ B)
  let K := G ⊔ J
  have sub : G ≤ K := le_sup_left
  have k : K.degree o = D := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,← j]
    congr 1
    ext v
    rw [SimpleGraph.mem_neighborFinset,SimpleGraph.sup_adj,SimpleGraph.fromRel_adj]
    constructor
    · rintro (a|⟨_,⟨_,a⟩|⟨rfl,a⟩⟩)
      · exact c ((G.mem_neighborFinset _ _).mpr a)
      · exact a
      · exact a
    · exact fun a => Or.inr ⟨((mem_erase.mp (f a)).1).symm,Or.inl ⟨rfl,a⟩⟩
  have l : Bounded K D := by
    intro v
    by_cases eq : v=o
    · subst v
      convert k.le using 1
      congr 1; exact Subsingleton.elim _ _
    have z : K.neighborFinset v ⊆ insert o (G.neighborFinset v) := by
      intro w a
      rw [SimpleGraph.mem_neighborFinset,SimpleGraph.sup_adj,SimpleGraph.fromRel_adj] at a
      rw [mem_insert,SimpleGraph.mem_neighborFinset]
      tauto
    have u := (card_le_card z).trans (card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at u
    have := hd v
    have ne : G.degree v ≠ D := fun e => m ⟨v,e⟩
    convert (show K.degree v ≤ D by omega) using 1
    congr 1; exact Subsingleton.elim _ _
  have up : G ⊔ H ≤ K ⊔ (H \ K) := by
    intro v w a
    by_cases e : K.Adj v w
    · exact Or.inl e
    exact Or.inr ⟨((SimpleGraph.sup_adj _ _ _ _).mp a).resolve_left (fun u => e (sub u)),e⟩
  refine ⟨V,inst,K,H \ K,rfl,l,⟨o,?_⟩,hc.mono sub,fun _ _ a => a.2,?_,?_⟩
  · convert k using 1; congr 1; exact Subsingleton.elim _ _
  · refine le_trans (card_le_card ?_) he
    exact edgeSubset _ _ sdiff_le
  · intro v w
    obtain ⟨p,q,a,c',f'⟩ := hr v w
    exact ⟨p,q,a.imp_right (fun z => up z),c'.imp_right (fun z => up z),
      f'.imp_right (fun z => up z)⟩

end DiameterThree
