module

public import DirectedKernels.Centers

public section

namespace DirectedKernels.Three

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : V → Finset V} {x : V}

lemma reverse_small (hs : size G + 4 ≤ 2 * Fintype.card V) :
    size (rev G) + 4 ≤ 2 * Fintype.card V := by rwa [rev_size]

lemma low_targets (G : V → Finset V) :
    arcs G (low G) (low (rev G)) = (centers G ∩ low (rev G)).card := by
  rw [flip_arcs, inter_comm, card_as_sum]
  refine sum_congr rfl ?_
  intro v hv
  obtain ⟨u, hu⟩ := card_eq_one.mp (mem_low.mp hv)
  have he : v ∈ centers G ↔ u ∈ low G := by
    simp only [centers, mem_biUnion]
    constructor
    · rintro ⟨w, hw, h'⟩
      have hw' := mem_rev.mpr h'
      rw [hu, mem_singleton] at hw'
      exact hw' ▸ hw
    · intro h'
      exact ⟨u, h', mem_rev.mp (by simp [hu])⟩
  rw [hu]
  by_cases h : u ∈ low G
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h), card_singleton, ite_eq_left (he.mpr h)]
  · have hx : ({u} : Finset V) ∩ low G = ∅ := by
      ext z
      by_cases hz : z = u <;> simp [hz, h]
    rw [hx, card_empty, ite_eq_right (he.not.mpr h)]

lemma low_sources (G : V → Finset V) :
    arcs G (low G) (low (rev G)) = (centers (rev G) ∩ low G).card := by
  rw [flip_arcs]
  simpa using low_targets (rev G)

lemma rectangle_size (G : V → Finset V) :
    size G + arcs G (low G) (low (rev G)) =
      (low G).card + (low (rev G)).card + arcs G (high G) (high (rev G)) := by
  have hu : arcs G (high G) univ + (low G).card = size G := by
    simpa [arcs, add_comm] using split_size G
  have hv := add_arcs (rev G) (high G) (subset_univ (low (rev G)))
  have ht := add_arcs G (low (rev G)) (subset_univ (low G))
  rw [flip_arcs G (high G) univ, flip_arcs G (high G) (high (rev G))] at *
  rw [flip_arcs G univ] at ht
  have hh : arcs (rev G) (low (rev G)) univ = (low (rev G)).card := by
    simpa [arcs] using sum_low (rev G)
  have hc : arcs (rev G) (low (rev G)) (high G) = arcs G (high G) (low (rev G)) := by
    rw [flip_arcs, rev_rev]
  rw [hc] at hv
  unfold high at *
  simp only [sdiff_eq_inter_compl, univ_inter] at hv ht
  omega

lemma rectangle_row (h : Within G) (hx : x ∈ centers (rev G)) :
    (centers G).card ≤ (rev G x ∩ centers G).card +
      (if x ∈ centers G then 1 else 0) + (if x ∈ low G then 1 else 0) := by
  obtain ⟨y, hy⟩ := center_iff.mp hx
  have hm : ∀ v, y ∈ G v → v = x := by
    intro v hv
    simpa [hy] using (mem_rev.mpr hv : v ∈ rev G y)
  have ht : centers G ⊆ (rev G x ∩ centers G) ∪ ({x} ∩ centers G) ∪ ({y} ∩ centers G) := by
    intro u hu
    rcases radius h hu y with he|he|⟨v, hv, he⟩
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mpr he.symm, hu⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨mem_singleton.mpr (hm _ he), hu⟩))
    · exact mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨mem_rev.mpr ((hm v he) ▸ hv), hu⟩))
  have hx' := (card_le_card ht).trans (card_union_le _ _)
  have ht' := card_union_le (rev G x ∩ centers G) ({x} ∩ centers G)
  have he : y ∈ centers G → x ∈ low G := by
    intro h'
    obtain ⟨v, hv, he⟩ := mem_biUnion.mp h'
    exact (hm _ he) ▸ hv
  rw [card_as_sum {x}, sum_singleton] at ht'
  rw [card_as_sum {y}, sum_singleton] at hx'
  by_cases hy' : y ∈ centers G
  · simp only [ite_eq_left hy', ite_eq_left (he hy')] at *
    omega
  · simp only [ite_eq_right hy'] at *
    omega

theorem rectangle (h : Within G) :
    (centers (rev G)).card * (centers G).card ≤
      arcs G (centers G) (centers (rev G)) +
        (centers G ∩ centers (rev G)).card + arcs G (low G) (low (rev G)) := by
  have hh := sum_le_sum (s := centers (rev G)) fun _ hv => rectangle_row h hv
  rw [sum_const_nat (m := (centers G).card) fun _ _ => rfl, sum_add_distrib,
    sum_add_distrib, ← card_as_sum, ← card_as_sum] at hh
  rw [flip_arcs, low_sources, inter_comm]
  exact hh

lemma outside_size (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    (high G \ (centers G ∪ centers (rev G))).card + (centers G).card + (centers (rev G)).card =
      (high G).card + (centers G ∩ centers (rev G)).card + arcs G (low G) (low (rev G)) := by
  rw [low_sources]
  have h₁ := card_inter_add_card_sdiff (high G) (centers G ∪ centers (rev G))
  have h₂ := card_union_add_card_inter (centers G) (centers (rev G))
  have h₃ := card_inter_add_card_sdiff (centers G ∪ centers (rev G)) (high G)
  rw [inter_comm (centers G ∪ centers (rev G))] at h₃
  have hh : (centers G ∪ centers (rev G)) \ high G = centers (rev G) ∩ low G := by
    ext v
    simp only [mem_sdiff, mem_union, mem_high, not_not, mem_inter]
    constructor
    · rintro ⟨hv | hv, hl⟩
      · exact False.elim ((mem_high.mp (center_high h hs hv)) hl)
      · exact ⟨hv, hl⟩
    · rintro ⟨hv, hl⟩
      exact ⟨.inr hv, hl⟩
  rw [hh] at h₃
  omega

lemma no_low_target (hx : x ∉ centers (rev G)) : G x ⊆ high (rev G) :=
  fun y hy => mem_high.mpr fun h' => hx (mem_biUnion.mpr ⟨y, h', mem_rev.mpr hy⟩)

lemma outside_count (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V) :
    2 * (high G \ (centers G ∪ centers (rev G))).card +
      arcs G (centers G) (high (rev G)) ≤ arcs G (high G) (high (rev G)) := by
  let L := high G \ (centers G ∪ centers (rev G))
  have hl : 2 * L.card ≤ arcs G L (high (rev G)) := by
    rw [mul_comm]
    have hh : ∀ x ∈ L, 2 ≤ (G x ∩ high (rev G)).card := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
      rw [inter_eq_left.mpr (no_low_target fun he => hx₂ (mem_union_right _ he))]
      exact many h hx₁
    simpa [arcs] using L.card_nsmul_le_sum _ 2 hh
  have ht : L ⊆ high G \ centers G := by
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨hu₁, fun he => hu₂ (mem_union_left _ he)⟩
  have hc := mono_arcs G ht (show high (rev G) ⊆ high (rev G) from by exact fun _ h => h)
  rw [← add_arcs G _ (center_high h hs)]
  exact Nat.add_le_add_right (hl.trans hc) _

lemma extra_count (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (ha : 2 ≤ (centers G).card) :
    arcs G (centers G) (centers (rev G)) + 3 * (centers G \ centers (rev G)).card ≤
      arcs G (centers G) (high (rev G)) +
      (centers G \ centers (rev G)).card * (centers (rev G)).card := by
  let A := centers G
  let B := centers (rev G)
  let J := high (rev G)
  have h₁ : 3 * (A \ B).card ≤ arcs G (A \ B) J := by
    rw [mul_comm]
    have hh : ∀ x ∈ A \ B, 3 ≤ (G x ∩ J).card := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
      rw [inter_eq_left.mpr (no_low_target hx₂)]
      exact (three_neighbors h hs ha hx₁).trans (card_le_card inter_subset_left)
    simpa [arcs] using (A \ B).card_nsmul_le_sum _ 3 hh
  have h₂ : arcs G (A \ B) B ≤ (A \ B).card * B.card := by
    simpa [arcs] using (A \ B).sum_le_card_nsmul (fun v => (G v ∩ B).card) B.card
      (fun _ _ => card_le_card inter_subset_right)
  have h₃ : arcs G (A ∩ B) B ≤ arcs G (A ∩ B) J :=
    mono_arcs G (fun _ h => h) (center_high h.reverse (reverse_small hs))
  have h₄ := add_arcs G B (show A ∩ B ⊆ A from inter_subset_left)
  have h₅ := add_arcs G J (show A ∩ B ⊆ A from inter_subset_left)
  have he : A \ (A ∩ B) = A \ B := by
    ext
    simp
  rw [he] at h₄ h₅
  change arcs G A B + 3 * (A \ B).card ≤ arcs G A J + (A \ B).card * B.card
  omega

end DirectedKernels.Three
