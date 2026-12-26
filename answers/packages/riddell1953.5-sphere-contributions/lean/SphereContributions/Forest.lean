module

public import SphereContributions.KernelDefs

/-! Forest extension and expansion of a virtual edge. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [DecidableEq I] [DecidableEq X]
variable {b : I → Finset X} {E F R A B : Finset I}
variable {e f g : I} {v x y z : X}

omit [DecidableEq I] in
theorem goodKernel.subset (h : goodKernel b E) (hs : R ⊆ E) : goodKernel b R := by
  refine ⟨fun i hi => h.1 i (hs hi), fun v => ?_, fun p => ?_⟩
  · exact (card_le_card (filter_subset_filter _ hs)).trans (h.2.1 v)
  · exact (card_le_card (filter_subset_filter _ hs)).trans (h.2.2 p)

omit [DecidableEq I] in
theorem forest.subset (ha : forest b A) (hs : R ⊆ A) : forest b R :=
  fun F hf hne => ha F (hf.trans hs) hne

omit [DecidableEq I] in
theorem forest.agree {c : I → Finset X} (ha : forest b A)
    (heq : ∀ i ∈ A, b i = c i) : forest c A := by
  intro F hf hne
  rw [← biUnion_congr (rfl : F = F) (fun i hi => heq i (hf hi))]
  exact ha F hf hne

theorem forest.attach (ha : forest b A) (hc : #(b e) = 2)
    (hv : v ∈ b e) (hn : v ∉ A.biUnion b) : forest b (insert e A) := by
  intro S hs hne
  by_cases he : e ∈ S
  · have hb : S.erase e ⊆ A := by
      intro i hi
      exact (mem_insert.mp (hs (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    rcases (S.erase e).eq_empty_or_nonempty with hz | hz
    · have hS : S = {e} := by rw [← insert_erase he, hz]; simp
      simp [hS,hc]
    · have hg : v ∉ (S.erase e).biUnion b := by
        intro h
        obtain ⟨i,hi,he'⟩ := mem_biUnion.mp h
        exact hn (mem_biUnion.mpr ⟨i,hb hi,he'⟩)
      have hw : insert v ((S.erase e).biUnion b) ⊆ S.biUnion b := by
        intro a h
        rcases mem_insert.mp h with rfl | h'
        · exact mem_biUnion.mpr ⟨e,he,hv⟩
        obtain ⟨i,hi,he'⟩ := mem_biUnion.mp h'
        exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,he'⟩
      have ht := card_le_card hw
      rw [card_insert_of_notMem hg] at ht
      have hc' := ha _ hb hz
      rw [card_erase_of_mem he] at hc'
      omega
  · exact ha S (fun i hi => (mem_insert.mp (hs hi)).resolve_left
      (by rintro rfl; exact he hi)) hne

/-- Expanding a virtual edge into a path through a fresh vertex preserves a forest. -/
theorem forest.expand {c : I → Finset X}
    (ha : forest c (insert e A)) (hne' : e ≠ f) (hag : ∀ i ∈ A, c i = b i)
    (hn : v ∉ A.biUnion b) (he : b e = {v,x}) (hf : b f = {v,y})
    (hx : v ≠ x) (hy : v ≠ y) (hc : c e = {x,y}) :
    forest b (insert f (insert e A)) := by
  have hb := (ha.subset (subset_insert _ _)).agree hag
  have he' := hb.attach (e := e) (by simp [he,hx]) (by simp [he] : v ∈ b e) hn
  have hf' := hb.attach (e := f) (by simp [hf,hy]) (by simp [hf] : v ∈ b f) hn
  intro S hS hne
  by_cases hsf : f ∈ S
  · by_cases hse : e ∈ S
    · have hs : S.erase f ⊆ insert e A :=
        fun _ hi => (mem_insert.mp (hS (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have ht := ha _ hs ⟨e,mem_erase.mpr ⟨hne',hse⟩⟩
      have hv : v ∉ (S.erase f).biUnion c := by
        intro h
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
        rcases mem_insert.mp (hs hi) with rfl | hia
        · simp [hc,hx,hy] at hi'
        · rw [hag _ hia] at hi'
          exact hn (mem_biUnion.mpr ⟨i,hia,hi'⟩)
      have hu : insert v ((S.erase f).biUnion c) ⊆ S.biUnion b := by
        intro a ha'
        rcases mem_insert.mp ha' with rfl | ha'
        · exact mem_biUnion.mpr ⟨e,hse,by simp [he]⟩
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ha'
        rcases mem_insert.mp (hs hi) with rfl | hia
        · rw [hc] at hi'
          rcases mem_insert.mp hi' with rfl | hi'
          · exact mem_biUnion.mpr ⟨_,hse,by simp [he]⟩
          · exact mem_biUnion.mpr ⟨f,hsf,by simp [hf,mem_singleton.mp hi']⟩
        · rw [hag _ hia] at hi'
          exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,hi'⟩
      have hc' := card_le_card hu
      rw [card_insert_of_notMem hv] at hc'
      rw [card_erase_of_mem hsf] at ht
      omega
    · apply hf' S _ hne
      intro a h
      rcases mem_insert.mp (hS h) with eq | hn'
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert.mpr (.inr ((mem_insert.mp hn').resolve_left
          (by rintro rfl; exact hse h)))
  · exact he' S (fun _ hi => (mem_insert.mp (hS hi)).resolve_left
      (by rintro rfl; exact hsf hi)) hne

theorem forest.extend (hf : forest b F) (hs : F ⊆ E) :
    ∃ A ∈ maximalForests b E, F ⊆ A := by
  let candidates := E.powerset.filter fun A => forest b A ∧ F ⊆ A
  have start : F ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr hs, hf, Subset.rfl⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image candidates card ⟨F,start⟩
  obtain ⟨ha,ha',hfa⟩ := mem_filter.mp hA
  refine ⟨A, mem_filter.mpr ⟨ha, ha', ?_⟩, hfa⟩
  intro B hb hab hfb
  exact eq_of_subset_of_card_le hab (hm B
    (mem_filter.mpr ⟨mem_powerset.mpr hb,hfb,hfa.trans hab⟩))

end

end SphereContributions
