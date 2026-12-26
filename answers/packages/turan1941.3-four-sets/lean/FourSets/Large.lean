module

public import FourSets.Neighbors

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private theorem around_sum (hu : Uniform V E) (x : ℕ) :
    ∑ f ∈ star E x, #(f.erase x) = 3 * #(star E x) := by
  refine Eq.trans (sum_congr rfl (g := fun _ => 3) ?_) (by simp [Nat.mul_comm])
  intro f hf
  rw [card_erase_of_mem (mem_star.mp hf).2, (hu _ (mem_star.mp hf).1).2]

theorem Mark.bounds (s : Terminal V E S) (q : Setting m V E)
    (h : Mark E S x z) (hw : ∀ y, y ∈ W ↔ Mark E S x y) :
    10 ≤ #W ∧ #W ≤ 12 := by
  constructor
  · let A := star (core E S) z
    have sep : (↑A : Set Pts).PairwiseDisjoint (fun f => f.erase z) := by
      intro f hf g hg hn
      refine disjoint_left.mpr fun y hy hy' => ?_
      exact hn (h.unique s q hf hg (mem_erase.mp hy).2 (mem_erase.mp hy').2
        (mem_erase.mp hy).1)
    have hsub : A.biUnion (fun f => f.erase z) ⊆ W.erase z := by
      intro y hy
      obtain ⟨f,hf,hy⟩ := mem_biUnion.mp hy
      obtain ⟨hf,hz⟩ := mem_star.mp hf
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨hn,(hw _).mpr (h.along s q hf hz hy)⟩
    have hc := card_le_card hsub
    rw [card_biUnion sep] at hc
    unfold A at hc
    rw [around_sum (core_uniform q.unif),h.2.1] at hc
    have := card_erase_add_one ((hw _).mpr h)
    omega
  · have hsub : W ⊆ (star E x).biUnion (fun f => f.erase x) := by
      intro y hy
      have hm := (hw _).mp hy
      obtain ⟨f,hf,hy⟩ := hm.2.2
      have hn : y ≠ x := fun he => (mem_sdiff.mp (hm.inside q.unif)).2 (he.symm ▸ h.1)
      exact mem_biUnion.mpr ⟨f,hf,mem_erase.mpr ⟨hn,hy⟩⟩
    have hc := (card_le_card hsub).trans card_biUnion_le
    rw [around_sum q.unif,(s.star_eq q.toTight h.1).2] at hc
    exact hc

theorem regular_size (hy : HenningYeo) (hu : Uniform V E) (hd : Subcubic V E)
    (tight : ∀ T, Covers T E → 3 * #V + 2 * #E ≤ 12 * #T)
    (hs : W ⊆ V) (hc : ∀ z ∈ W, #(star E z) = 3)
    (closed : ∀ f ∈ E, ∀ z ∈ W, z ∈ f → f ⊆ W) :
    ∃ k : ℕ, 8 * k = 3 * #W := by
  let G := E.filter (fun f => f ⊆ W)
  have sub : G ⊆ E := filter_subset _ _
  have ug : Uniform W G := fun f hf => ⟨(mem_filter.mp hf).2,(hu _ (sub hf)).2⟩
  have exact_star : ∀ z ∈ W, star G z = star E z := by
    intro z hz
    refine Subset.antisymm (star_le sub) ?_
    intro f hf
    obtain ⟨hm,hf⟩ := mem_star.mp hf
    exact mem_star.mpr ⟨mem_filter.mpr ⟨hm,closed f hm _ hz hf⟩,hf⟩
  have h3 : ∀ z ∈ W, #(star G z) = 3 :=
    fun z hz => by rw [exact_star _ hz,hc _ hz]
  have deg := degree_sum ug
  rw [sum_congr rfl h3, sum_const,nsmul_eq_mul,Nat.cast_id] at deg
  have uh : Uniform (V \ W) (E \ G) := by
    intro f hf
    obtain ⟨he,hg⟩ := mem_sdiff.mp hf
    exact ⟨fun y hy => mem_sdiff.mpr ⟨(hu _ he).1 hy,
      fun hw => hg (mem_filter.mpr ⟨he,closed f he y hw hy⟩)⟩, (hu _ he).2⟩
  have dh : Subcubic (V \ W) (E \ G) := fun z hz =>
    (card_le_card (star_le sdiff_subset)).trans (hd _ (mem_sdiff.mp hz).1)
  obtain ⟨T,ht,at₁⟩ := hy.uniform ug (fun z hz => (h3 _ hz).le)
  obtain ⟨U,hh,au⟩ := hy.uniform uh dh
  have cov := ht.union hh
  rw [union_sdiff_of_subset sub] at cov
  have lb := tight _ cov
  have hu' := card_union_le T U
  have hw := card_sdiff_add_card_eq_card hs
  have he := card_sdiff_add_card_eq_card sub
  exact ⟨#T,by omega⟩

theorem Setting.false (q : Setting m V E) : False := by
  classical
  have h : Selected V E ∅ := ⟨empty_subset _,by simp⟩
  obtain ⟨S,_,s⟩ := h.finish
  obtain ⟨z,_,x,hm⟩ := s.some_mark q (by rw [s.count_three q]; decide)
    (fun _ hz => (mem_filter.mp hz).2)
  let W := (V \ S).filter (Mark E S x)
  have hw : ∀ y, y ∈ W ↔ Mark E S x y := by
    intro y
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.inside q.unif,h⟩⟩
  obtain ⟨lo,hi⟩ := hm.bounds s q hw
  have closed : ∀ f ∈ core E S, ∀ z ∈ W, z ∈ f → f ⊆ W :=
    fun _ hf _ hz hm _ hy => (hw _).mpr (((hw _).mp hz).along s q hf hm hy)
  obtain ⟨k,hk⟩ := regular_size q.hy (core_uniform q.unif) s.stop (s.eq_lower q)
    (show W ⊆ V \ S from filter_subset _ _) (fun _ hy => ((hw _).mp hy).2.1) closed
  omega

theorem lower_from_bounds (cm : ChvatalMcDiarmid) (hl : HenningLowenstein) (hy : HenningYeo)
    (_hm : 0 < m) (hv : #V = 7*m+3) (hu : Uniform V E) (ht : Turan V E (4*m+3)) :
    7*m+3 ≤ #E := by
  have h := (transversal_iff hu (by omega)).mp ht
  rw [show #V - (4*m+3) + 1 = 3*m+1 by omega] at h
  by_contra! he
  have q : Obstruction m V E := ⟨hv,hu,by omega,h⟩
  obtain ⟨hc,hd⟩ := q.structure_bounds cm hy
  exact Setting.false ⟨⟨q,hc,hd⟩,cm,hl,hy⟩

end FourSets
