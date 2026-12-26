module

public import OddDiameter.Relay

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x y z v u w t : V} {n : ℕ}

variable {g : V → V}

lemma edge_label (hg : ∀ a ∈ direct G, g a.1 = g a.2)
    (hx : Branch G x) (hy : Branch (rev G) y) (he : y ∈ G x) : g x = g y :=
  hg (x,y) (mem_direct.mpr ⟨he, hx, hy⟩)

lemma last_label (h : Within G n) (hg : ∀ a ∈ direct G, g a.1 = g a.2)
    (ht : Branch G t ∧ Branch (rev G) t) (he : w = t ∨ t ∈ G w) :
    relay G g w = g t := by
  rcases he with he|he
  · subst w
    exact relay_branch ht.1
  · by_cases hw : Branch G w
    · exact (relay_branch hw).trans (edge_label hg hw ht.2 he)
    · exact relay_small h hw he

lemma indirect_label (h : Within G n) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hg : ∀ a ∈ direct G, g a.1 = g a.2) (ht : t ∈ clean G)
    (hu : ¬ Branch (rev G) u) (hw : w ∈ G u) (he : w = t ∨ t ∈ G w) :
    relay G g u = g t := by
  have hb := leaf_high h hs hr (mem_sdiff.mp ht).1
  by_cases hbu : Branch G u
  · have hbw : Branch (rev G) w := by
      by_contra hn
      exact hu (before_small h hr hw hn)
    rw [relay_branch hbu, edge_label hg hbu hbw hw]
    rcases he with he|he
    · rw [he]
    · exact edge_label hg (clean_exit ht hb.2 hbw he) hb.2 he
  · rw [relay_small h hbu hw]
    rcases he with he|he
    · rw [he]
    · exact edge_label hg (after_small h hs hw hbu) hb.2 he

omit [Fintype V] in
lemma walk_two (hs : n ≤ 2) (h : Walk G u t n) :
    u = t ∨ ∃ w ∈ G u, w = t ∨ t ∈ G w := by
  cases n with
  | zero => exact .inl h.zero
  | succ n =>
    obtain ⟨w, hw, he⟩ := h.first
    refine .inr ⟨w, hw, ?_⟩
    cases n with
    | zero => exact .inl he.zero
    | succ n =>
      obtain ⟨z, hz, ht⟩ := he.first
      rw [show n = 0 by omega] at ht
      exact .inr (ht.zero ▸ hz)

lemma route_label (h : Within G n) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hg : ∀ a ∈ direct G, g a.1 = g a.2) (hx : x ∈ clean G) (ht : t ∈ clean G)
    (hp : ∃ s ≤ 3, Walk G x t s) :
    g x = g t ∨ ∃ u ∈ G x, (¬ Branch (rev G) u ∧ relay G g u = g t) ∨
      (Branch (rev G) u ∧ g t ∈ (G u).image (relay G g)) := by
  have hb := leaf_high h hs hr (mem_sdiff.mp hx).1
  obtain ⟨s, hn, hw⟩ := hp
  cases s with
  | zero => exact .inl (congrArg _ hw.zero)
  | succ s =>
    obtain ⟨u, hu, he⟩ := hw.first
    rcases walk_two (by omega) he with hm|⟨w, hw, hw'⟩
    · subst u
      exact .inl (edge_label hg hb.1 (leaf_high h hs hr (mem_sdiff.mp ht).1).2 hu)
    · refine .inr ⟨u, hu, ?_⟩
      by_cases hb' : Branch (rev G) u
      · exact .inr ⟨hb', mem_image.mpr ⟨w, hw,
          last_label h hg (leaf_high h hs hr (mem_sdiff.mp ht).1) hw'⟩⟩
      · exact .inl ⟨hb', indirect_label h hs hr hg ht hb' hw hw'⟩

lemma label_bound (h : Budget G 5) (hs : ¬ HasRun G 2) (hr : ¬ HasRun (rev G) 2)
    (hl : ∀ a, a ∉ G a) (hg : ∀ a ∈ direct G, g a.1 = g a.2) :
    ((clean G).image g).card + (branches G).card ≤ excess G + 4 := by
  by_cases hn : (clean G).Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hx' := (mem_sdiff.mp hx).1
    have hb := leaf_high h.enlarge hs hr hx'
    obtain ⟨v, hv⟩ := exceptional h hs hr hl hx'
    by_cases hd : ∃ y ∈ G x, Branch (rev G) y
    · obtain ⟨y, hy, hby⟩ := hd
      have he : x ≠ y := fun e => hl _ (e ▸ hy)
      let S := ((G x).erase y).image (relay G g)
      let R := (G y).image (relay G g)
      have ht : (clean G).image g ⊆ insert (g x) (S ∪ R) := by
        intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        have hf := (hv t (mem_sdiff.mp ht).1).resolve_right fun hh => hh.2 y hy hby
        rcases route_label h.enlarge hs hr hg hx ht hf with h₀|⟨u, hu, ⟨h₁, h₂⟩|⟨h₁, h₂⟩⟩
        · exact mem_insert.mpr (.inl h₀.symm)
        · have hne : u ≠ y := by intro e; subst u; exact h₁ hby
          exact mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_image.mpr
            ⟨u, mem_erase.mpr ⟨hne, hu⟩, h₂⟩))))
        · rw [unique_exit hx' hb.1 hu h₁ hy hby] at h₂
          exact mem_insert.mpr (.inr (mem_union.mpr (.inr h₂)))
      have h₁ := card_le_card ht
      have h₂ := card_insert_le (g x) (S ∪ R)
      have h₃ := card_union_le S R
      have h₄ : S.card ≤ ((G x).erase y).card := card_image_le
      have h₅ : R.card ≤ (G y).card := card_image_le
      have h₆ := two_degrees G he
      have h₇ := card_erase_add_one hy
      omega
    · let C := insert (g x) ((G x).image (relay G g))
      have ht : (clean G).image g ⊆ insert (g v) C := by
        intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        by_cases he : t = v
        · exact mem_insert.mpr (.inl (congrArg g he))
        apply mem_insert_of_mem
        have hf := (hv t (mem_sdiff.mp ht).1).resolve_right fun hh => he hh.1
        rcases route_label h.enlarge hs hr hg hx ht hf with h₀|⟨u, hu, ⟨_, h₂⟩|⟨h₁, _⟩⟩
        · exact mem_insert.mpr (.inl h₀.symm)
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨u, hu, h₂⟩))
        · exact False.elim (hd ⟨u, hu, h₁⟩)
      have h₁ := card_le_card ht
      have h₀ := card_insert_le (g v) C
      have h₂ := card_insert_le (g x) ((G x).image (relay G g))
      unfold C at h₀ h₁
      have h₃ : ((G x).image (relay G g)).card ≤ (G x).card := card_image_le
      have h₄ := one_degree G x
      omega
  · rw [not_nonempty_iff_eq_empty.mp hn, image_empty, card_empty]
    have := surplus G
    omega

end OddDiameter
