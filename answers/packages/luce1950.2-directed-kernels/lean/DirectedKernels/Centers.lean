module

public import DirectedKernels.Degrees

public section

namespace DirectedKernels.Three

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : V → Finset V} {x : V}

lemma neighbors (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (hx : x ∈ centers G) :
    (high G \ centers G).card + (G x ∩ centers G).card + 2 ≤
      2 * (G x ∩ high G).card := by
  let W := insert x (G x ∩ high G)
  have hw : W ⊆ high G := insert_subset (center_high h hs hx) inter_subset_right
  have ht : (centers G)ᶜ ∪ (G x ∩ centers G) ⊆ W.biUnion G := by
    intro y hy
    apply mem_biUnion.mpr
    rcases mem_union.mp hy with hy|hy
    · have hn := mem_compl.mp hy
      rcases radius h hx y with rfl|he|⟨z, hz, hyz⟩
      · exact False.elim (hn hx)
      · exact ⟨x, mem_insert_self _ _, he⟩
      · have hh : z ∈ high G :=
          mem_high.mpr fun h' => hn (mem_biUnion.mpr ⟨z, h', hyz⟩)
        exact ⟨z, mem_insert_of_mem (mem_inter.mpr ⟨hz, hh⟩), hyz⟩
    · exact ⟨x, mem_insert_self _ _, (mem_inter.mp hy).1⟩
  have hd : Disjoint (centers G)ᶜ (G x ∩ centers G) :=
    disjoint_left.mpr fun _ h₁ h₂ => mem_compl.mp h₁ (mem_inter.mp h₂).2
  have hc := (card_le_card ht).trans card_biUnion_le
  rw [card_union_of_disjoint hd] at hc
  have hl : (high G \ W).card * 2 ≤ ∑ v ∈ high G \ W, (G v).card := by
    simpa using (high G \ W).card_nsmul_le_sum (fun v => (G v).card) 2
      (fun v hv => many h (mem_sdiff.mp hv).1)
  have hu := card_compl_add_card (centers G)
  have hk := card_insert_le x (G x ∩ high G)
  have hh : W.card ≤ (G x ∩ high G).card + 1 := hk
  have hv := card_sdiff_add_card_eq_card hw
  have he := card_sdiff_add_card_eq_card (center_high h hs)
  have ht' := sum_sdiff (f := fun v => (G v).card) hw
  have hm := split_size G
  have hp := add_degrees G
  omega

lemma two_neighbors (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (hx : x ∈ centers G) : 2 ≤ (G x ∩ high G).card := by
  have hi : G x ∩ high G ⊆ (high G \ centers G) ∪ (G x ∩ centers G) := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
    by_cases he : y ∈ centers G
    · exact mem_union_right _ (mem_inter.mpr ⟨hy₁, he⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy₂, he⟩)
  have hc := (card_le_card hi).trans (card_union_le _ _)
  have := neighbors h hs hx
  omega

lemma enough_outside (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (ha : 2 ≤ (centers G).card) : 3 ≤ (high G \ centers G).card := by
  by_contra hsmall
  have hcen := center_high h hs
  have hc := card_sdiff_add_card_eq_card hcen
  have hd := add_degrees G
  have h₁ := count_internal h hs
  have h₂ : (low G).card ≤ ∑ u ∈ low G, (rev G u).card := by
    simpa using (low G).card_nsmul_le_sum (fun v => (rev G v).card) 1
      (fun v _ => h.reverse.positive v)
  have h₃ : (centers G).card * 2 ≤ arcs G (centers G) (high G) := by
    simpa [arcs] using (centers G).card_nsmul_le_sum (fun v => (G v ∩ high G).card) 2
      (fun _ hv => two_neighbors h hs hv)
  have h₄ := add_arcs G (high G) hcen
  have hq : (high G \ centers G).card = 2 := by omega
  have hu : ∀ v ∈ low G, 1 = (rev G v).card := by
    apply (sum_eq_sum_iff_of_le (f := fun _ => 1) (g := fun v => (rev G v).card)
      (fun v _ => h.reverse.positive v)).mp
    rw [card_eq_sum_ones] at h₂
    have hd' := card_eq_sum_ones (low G)
    omega
  have ht : ∀ v ∈ centers G, 2 = (G v ∩ high G).card := by
    apply (sum_eq_sum_iff_of_le (f := fun _ => 2) (g := fun v => (G v ∩ high G).card)
      (fun _ hv => two_neighbors h hs hv)).mp
    rw [sum_const_nat (m := 2) fun _ _ => rfl]
    change _ = arcs G (centers G) (high G)
    omega
  have ho : ∀ v ∈ high G, ∀ w ∈ centers G, w ∉ G v := by
    intro v hv w hw he
    by_cases hh : v ∈ centers G
    · have hl := neighbors h hs hh
      have hp := ht v hh
      have hw' := card_pos.mpr (show (G v ∩ centers G).Nonempty from
        ⟨w, mem_inter.mpr ⟨he, hw⟩⟩)
      omega
    · have hp : 0 < arcs G (high G \ centers G) (high G) :=
        sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨v, mem_sdiff.mpr ⟨hv, hh⟩, card_pos.mpr ⟨w, mem_inter.mpr ⟨he, hcen hw⟩⟩⟩
      omega
  obtain ⟨a, hA, b, hB, hne⟩ := one_lt_card.mp ha
  rcases radius h hA b with hab|hab|⟨u, hau, hub⟩
  · exact hne hab.symm
  · exact ho _ (hcen hA) _ hB hab
  have hU : u ∈ low G := by
    by_contra hnu
    exact ho _ (mem_high.mpr hnu) _ hB hub
  have huniq : ∀ v, u ∈ G v → v = a := by
    intro v hv
    exact card_le_one.mp (hu u hU).symm.le v (mem_rev.mpr hv) a (mem_rev.mpr hau)
  rcases radius h hB u with hbu|hbu|⟨v, hbv, hvu⟩
  · exact (mem_high.mp (hcen (hbu ▸ hB))) hU
  · exact hne (huniq b hbu).symm
  · exact ho _ (hcen hB) _ hA (huniq v hvu ▸ hbv)

theorem three_neighbors (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (ha : 2 ≤ (centers G).card) (hx : x ∈ centers G) : 3 ≤ (G x ∩ high G).card := by
  have hq := enough_outside h hs ha
  have hn := neighbors h hs hx
  omega

end DirectedKernels.Three
