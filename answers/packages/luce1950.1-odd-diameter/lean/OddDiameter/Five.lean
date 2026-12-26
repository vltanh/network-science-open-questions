module

public import OddDiameter.Labels

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y z v u w t : V} {n : ℕ}

lemma clean_bound (h : Budget G 5) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hl : ∀ a, a ∉ G a) :
    (support G).card + (branches G).card ≤ (direct G).card + (dirty G).card + excess G + 4 := by
  have ha : ∀ e ∈ direct G, e.1 ∈ support G ∧ e.2 ∈ support G ∧ e.1 ≠ e.2 := by
    rintro ⟨x,y⟩ he
    obtain ⟨hm, hx, hy⟩ := mem_direct.mp he
    exact ⟨mem_support.mpr (.inl hx), mem_support.mpr (.inr hy), fun h : x = y => hl y (h ▸ hm)⟩
  obtain ⟨g, _, hg, hb⟩ := leaf_labels _ _ ha
  have ht := label_bound h hs hr hl hg
  let A := ((dirty G).image Prod.snd).image g
  have hh : A.card ≤ (dirty G).card := card_image_le.trans card_image_le
  have hf : (leaves (support G) (direct G)).image g ⊆ (clean G).image g ∪ A := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    by_cases he : v ∈ (dirty G).image Prod.snd
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨v, he, rfl⟩))
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hv, he⟩, rfl⟩))
  have hu := (card_le_card hf).trans (card_union_le _ _)
  omega

theorem short_gap (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2) :
    Fintype.card V + (branches G).card ≤ 2 * excess G + 4 + (branches (rev G)).card := by
  have ha := edge_budget h.enlarge hr
  have hb := clean_bound h hs hr hl
  omega

theorem no_long (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2) :
    Fintype.card V ≤ 2 * excess G + 4 := by
  have hl' : ∀ a, a ∉ rev G a := fun a ha => hl a (mem_rev.mp ha)
  have hs' : ¬ HasRun (rev (rev G)) 2 := by rwa [rev_rev]
  have h₁ := short_gap h hl hs hr
  have h₂ := short_gap h.reverse hl' hr hs'
  rw [rev_rev, rev_excess h.enlarge] at h₂
  omega

theorem diameter_five (h : Budget G 5) (hl : ∀ a, a ∉ G a)
    (hm : 5 < Fintype.card V) : 3 * Fintype.card V ≤ 2 * size G + 4 := by
  have he := excess_size h.enlarge
  by_cases hr : HasRun G 2 ∨ HasRun (rev G) 2
  · have ht := either_run (k := 2) le_rfl h hm hr
    omega
  · have ht := no_long h hl (not_or.mp hr).1 (not_or.mp hr).2
    omega

end OddDiameter
