module

public import FourSets.Basic

public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private theorem drop_size (ha : #A = 4) :
    #(A.erase x) = 3 ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · simp [card_erase_of_mem hx, ha, hx]
  · simp [ha, hx]

private theorem drop_inj (ha : #A = 4) (hb : #B = 4)
    (h : A.erase x = B.erase x) : A = B := by
  have hx : x ∈ A ↔ x ∈ B := by rw [← drop_size ha, ← drop_size hb, h]
  by_cases hxa : x ∈ A
  · exact (insert_erase hxa).symm.trans
      ((congrArg (insert x) h).trans (insert_erase (hx.mp hxa)))
  · rwa [erase_eq_of_notMem hxa, erase_eq_of_notMem (mt hx.mpr hxa)] at h

private theorem shrunk_degrees (hd : Subcubic V E) :
    Subcubic (V.erase z) (shrink E z) := by
  intro x hx
  have hs : star (shrink E z) x ⊆ shrink (star E x) z := by
    intro f hf
    obtain ⟨hf,hm⟩ := mem_star.mp hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact mem_image_of_mem _ (mem_star.mpr ⟨ha,(mem_erase.mp hm).2⟩)
  exact (card_le_card hs).trans
    (card_image_le.trans (hd _ (mem_erase.mp hx).2))

private theorem shrunk_piece (hu : Uniform V E) (hz : z ∈ V)
    (hdeg : #(star E z) ≤ 2) {c : Tri} (hc : z ∈ c.r)
    (hs : Piece (V.erase z) (shrink E z) (c.base.erase z) (shrink c.edges z)) :
    Piece V E c.base c.edges := by
  have hsub : c.edges ⊆ E := by
    intro f hf
    have he : f.erase z ∈ shrink E z := hs.2.1 (mem_image_of_mem _ hf)
    obtain ⟨a,ha,h⟩ := mem_image.mp he
    exact drop_inj (hu _ ha).2 (c.uniform _ hf).2 h ▸ ha
  have hz' : z ∈ c.base := mem_union_right _ hc
  have eq : star c.edges z = star E z := by
    apply eq_of_subset_of_card_le
    · exact filter_subset_filter _ hsub
    · rwa [(c.neighborhood hz').1]
  refine ⟨?_,hsub,?_⟩
  · intro y hy
    by_cases he : y = z
    · exact he.symm ▸ hz
    · exact (mem_erase.mp (hs.1 (mem_erase.mpr ⟨he,hy⟩))).2
  · intro f hf
    by_cases hm : z ∈ f
    · exact Or.inl (mem_star.mp (eq.symm ▸ (mem_star.mpr ⟨hf,hm⟩ : f ∈ star E z) :
        f ∈ star c.edges z)).1
    rcases hs.2.2 (f.erase z) (mem_image_of_mem _ hf) with h|h
    · obtain ⟨a,ha,h⟩ := mem_image.mp h
      exact Or.inl (drop_inj (c.uniform _ ha).2 (hu _ hf).2 h ▸ ha)
    · refine Or.inr (disjoint_left.mpr fun x hx hx' => ?_)
      have hn : x ≠ z := by rintro rfl; contradiction
      exact disjoint_left.mp h (mem_erase.mpr ⟨hn,hx⟩) (mem_erase.mpr ⟨hn,hx'⟩)

theorem equality_piece (hy : HenningYeo) (hu : Uniform V E) (hd : Subcubic V E)
    (heq : ∀ T, Covers T E → 3 * #V + 2 * #E ≤ 12 * #T)
    (hz : z ∈ V) (hdz : #(star E z) ≤ 2) :
    ∃ C : Tri, z ∈ C.base ∧ Piece V E C.base C.edges := by
  have hu' : ∀ f ∈ shrink E z, f ⊆ V.erase z ∧ (#f = 3 ∨ #f = 4) := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    refine ⟨erase_subset_erase z (hu _ ha).1, ?_⟩
    by_cases hm : z ∈ a
    · exact Or.inl ((drop_size (hu _ ha).2).mpr hm)
    · exact Or.inr (by rw [erase_eq_of_notMem hm, (hu _ ha).2])
  have ht : #(triples (shrink E z)) ≤ 2 := by
    have hs : triples (shrink E z) ⊆ shrink (star E z) z := by
      intro f hf
      obtain ⟨hf,hm⟩ := mem_filter.mp hf
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
      exact mem_image_of_mem _ (mem_star.mpr ⟨ha, (drop_size (hu _ ha).2).mp hm⟩)
    exact (card_le_card hs).trans (card_image_le.trans hdz)
  rcases hy _ _ hu' (shrunk_degrees hd) ht with ⟨T,hc,hb⟩|h
  · have hcov : Covers T E :=
      fun _ hf => (hc _ (mem_image_of_mem _ hf)).weaken (erase_subset _ _)
    have he := heq _ hcov
    have hv := card_erase_add_one hz
    have he' : #(shrink E z) ≤ #E := card_image_le
    omega
  · obtain ⟨c,hz',hp⟩ := h z (notMem_erase z V)
    exact ⟨c,mem_union_right _ hz',shrunk_piece hu hz hdz hz' hp⟩

theorem HenningYeo.uniform (hy : HenningYeo) (hu : Uniform V E) (hd : Subcubic V E) :
    ∃ T, Covers T E ∧ 12 * #T ≤ 3 * #V + 2 * #E := by
  have ht : triples E = ∅ := by
    refine eq_empty_of_forall_notMem fun f hf => ?_
    obtain ⟨hf,hm⟩ := mem_filter.mp hf
    have := (hu _ hf).2
    omega
  rcases hy V E (fun _ hf => ⟨(hu _ hf).1,Or.inr (hu _ hf).2⟩) hd
      (by simp [ht]) with ⟨T,hc,hb⟩|h
  · exact ⟨T,hc,by simpa [ht] using hb⟩
  · obtain ⟨z,hz⟩ := exists_notMem V
    obtain ⟨c,hz',hp⟩ := h z hz
    have hz'' : z ∈ c.base := mem_union_right _ hz'
    obtain ⟨f,hf,hm,_⟩ := (c.neighborhood hz'').2 z hz''
    have h₃ := (drop_size (c.uniform _ hf).2).mpr hm
    have h₄ := (hu (f.erase z) (hp.2.1 (mem_image_of_mem _ hf))).2
    omega

end FourSets
