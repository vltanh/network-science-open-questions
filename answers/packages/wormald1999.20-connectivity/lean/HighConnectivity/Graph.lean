module

public import HighConnectivity.Switch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HighConnectivity

variable {V : Type}

/-- Expansion and the bounded-size test imply the neighborhood inequality up to half the graph. See `lem:neighborhood`. -/
theorem neighborhood {V : Type} (G : V → V → Prop) (U : Finset V)
    (d : ℕ) (ε : ℝ) (hr : regular G U d) (hx : expands G U ε)
    (hb : ∀ S ⊆ U, 2 ≤ S.card → ε*S.card < (d:ℝ)^2 → d ≤ (boundary G U S).card)
    (S : Finset V) (hs : S ⊆ U) (hne : 0 < S.card) (hh : 2*S.card ≤ U.card) :
    d ≤ (boundary G U S).card := by
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    have hu : x ∈ U := hs (mem_singleton_self x)
    rw [← hr.2.2 x hu]
    apply card_le_card
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.mp hv
    have hn : v ≠ x := by
      intro he
      subst v
      exact hr.1 x h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, by simpa using hn⟩,
      x, mem_singleton_self x, hr.2.1 x v h⟩
  have h2 : 2 ≤ S.card := by omega
  by_contra! h
  have hc : cut G U S ≤ d^2 := by
    calc
      cut G U S ≤ (boundary G U S).card • d := by
        apply sum_le_card_nsmul
        intro v hv
        have hu := (mem_sdiff.mp (mem_filter.mp hv).1).1
        rw [← hr.2.2 v hu]
        exact card_le_card (filter_subset_filter _ hs)
      _ ≤ d^2 := by simpa [smul_eq_mul, sq] using Nat.mul_le_mul_right d h.le
  have hc' : (cut G U S : ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hc
  exact h.not_ge (hb S hs h2 ((hx S hs hne hh).trans_le hc'))

/-- Removing fewer than d vertices leaves a path between every pair of surviving vertices. See `thm:connectivity`. -/
theorem vertexConnectivity {V : Type} (G : V → V → Prop) (U : Finset V)
    (d : ℕ) (ε : ℝ) (hn : d < U.card) (hr : regular G U d) (hx : expands G U ε)
    (hb : ∀ S ⊆ U, 2 ≤ S.card → ε*S.card < (d:ℝ)^2 → d ≤ (boundary G U S).card) :
    connected G U d := by
  refine ⟨hn, ?_⟩
  intro X hX hd x h₁ y h₂
  by_contra h
  let Y := U \ X
  let S := Y.filter (path G Y x)
  let T := Y \ S
  have hs : S ⊆ Y := filter_subset _ _
  have ht : T ⊆ Y := sdiff_subset
  have hy : Y ⊆ U := sdiff_subset
  have hxs : x ∈ S := mem_filter.mpr ⟨h₁, Relation.ReflTransGen.refl⟩
  have hyt : y ∈ T := mem_sdiff.mpr ⟨h₂, fun hy => h (mem_filter.mp hy).2⟩
  have hc (x : V) (hu : x ∈ U) (hny : x ∉ X) : x ∈ Y := mem_sdiff.mpr ⟨hu, hny⟩
  by_cases hside : 2*S.card ≤ U.card
  · have hbound : boundary G U S ⊆ X := by
      intro v hv
      obtain ⟨hu, w, hw, ha⟩ := mem_filter.mp hv
      obtain ⟨hw', hp⟩ := mem_filter.mp hw
      obtain ⟨hv', hn'⟩ := mem_sdiff.mp hu
      by_contra hnx
      have hnv := hc v hv' hnx
      exact hn' (mem_filter.mpr ⟨hnv, Relation.ReflTransGen.tail hp
        ⟨hw', hnv, hr.2.1 v w ha⟩⟩)
    have hcard := neighborhood G U d ε hr hx hb S (hs.trans hy) (card_pos.mpr ⟨x, hxs⟩) hside
    exact hd.not_ge (hcard.trans (card_le_card hbound))
  · have hside' : 2*T.card ≤ U.card := by
      dsimp only [T]
      rw [card_sdiff_of_subset hs]
      have hle := card_le_card hy
      omega
    have hbound : boundary G U T ⊆ X := by
      intro v hv
      obtain ⟨hu, w, hw, ha⟩ := mem_filter.mp hv
      obtain ⟨hw', hnw⟩ := mem_sdiff.mp hw
      obtain ⟨hv', hn'⟩ := mem_sdiff.mp hu
      by_contra hnx
      have hnv := hc v hv' hnx
      have hsv : v ∈ S := by
        by_contra hns
        exact hn' (mem_sdiff.mpr ⟨hnv, hns⟩)
      exact hnw (mem_filter.mpr ⟨hw', Relation.ReflTransGen.tail (mem_filter.mp hsv).2
        ⟨hnv, hw', ha⟩⟩)
    have hcard := neighborhood G U d ε hr hx hb T (ht.trans hy) (card_pos.mpr ⟨y, hyt⟩) hside'
    exact hd.not_ge (hcard.trans (card_le_card hbound))

end HighConnectivity
