module

public import PositiveDiameter.Blocks

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} [Fintype V] {G : V → V → Prop} {n : ℕ} {P : Profile V n} {x y z : V}

omit [Fintype V] in
lemma Profile.spine_unique (hi : 0 < P.level x ∧ P.level x < n) (hs : x ∈ P.spine) :
    x = P.point (P.level x - 1) := by
  have hu := internal hi
  unfold spine at hs
  obtain ⟨i, hi', he⟩ := mem_image.mp
    ((mem_insert.mp ((mem_insert.mp hs).resolve_left hu.2.1)).resolve_left hu.1)
  subst x
  rw [P.point_level hi', Nat.add_sub_cancel]

lemma gap_mem {p : V × V} : p ∈ P.gaps ↔ p.1 ∈ P.extras ∧ p.2 ∈ P.extras ∧
    P.level p.1 + 1 < P.level p.2 := by simp [Profile.gaps, and_assoc]

lemma many_extras (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card) :
    (block G x).card ≤ ((block G x) ∩ P.extras).card + 1 := by
  obtain ⟨_, _, hclass⟩ := large_block hn hf hx
  have hs : (block G x \ P.extras).card ≤ 1 := by
    apply card_le_one.mpr
    have ht : ∀ v ∈ block G x \ P.extras, v = P.point (P.level x - 1) := by
      intro v hv
      obtain ⟨hm, he⟩ := mem_sdiff.mp hv
      have hl := ((hclass v).mp hm).1
      have hi := (large_block hn hf hx).1
      have hc : v ∈ P.spine := by simpa [Profile.extras] using he
      rw [← hl]
      exact Profile.spine_unique (by omega) hc
    exact fun u hu v hv => (ht u hu).trans (ht v hv).symm
  have he := card_inter_add_card_sdiff (block G x) P.extras
  omega

theorem localized (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card) (hy : y ∈ P.extras) :
    P.level x ≤ P.level y + 1 ∧ P.level y ≤ P.level x + 1 := by
  have hb : (P.holes G).card + 2 ≤ (block G x).card := by omega
  have hs := many_extras hn hf hb
  have ht := (large_block hn hf hb).2.2
  constructor
  · by_contra hh
    have hh' : ((block G x) ∩ P.extras).card ≤ P.gaps.card := by
      apply card_le_card_of_injOn (fun v => (y, v))
      · intro v hv
        obtain ⟨hm, he⟩ := mem_inter.mp hv
        have hl := ((ht v).mp hm).1
        exact gap_mem.mpr ⟨hy, he, by dsimp only; omega⟩
      · exact fun _ _ _ _ e => (Prod.mk.inj e).2
    omega
  · by_contra hh
    have hh' : ((block G x) ∩ P.extras).card ≤ P.gaps.card := by
      apply card_le_card_of_injOn (fun v => (v, y))
      · intro v hv
        obtain ⟨hm, he⟩ := mem_inter.mp hv
        have hl := ((ht v).mp hm).1
        exact gap_mem.mpr ⟨he, hy, by dsimp only; omega⟩
      · exact fun _ _ _ _ e => (Prod.mk.inj e).1
    omega

lemma close_blocks (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + P.gaps.card + 2 ≤ (block G y).card) :
    P.level x ≤ P.level y + 1 ∧ P.level y ≤ P.level x + 1 := by
  have hb : (P.holes G).card + 2 ≤ (block G y).card := by omega
  have hs := many_extras hn hf hb
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((block G y) ∩ P.extras).card by omega)
  obtain ⟨hm, he⟩ := mem_inter.mp hv
  have hl := (((large_block hn hf hb).2.2 v).mp hm).1
  simpa only [hl] using localized hn hf hx he

theorem at_most_two (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + P.gaps.card + 2 ≤ (block G y).card)
    (hz : (P.holes G).card + P.gaps.card + 2 ≤ (block G z).card) :
    Twins G x y ∨ Twins G x z ∨ Twins G y z := by
  have hl := close_blocks hn hf hx hy
  have hm := close_blocks hn hf hx hz
  have hk := close_blocks hn hf hy hz
  have h₁ := large_block hn hf (x := x) (by omega)
  have h₂ := large_block hn hf (x := y) (by omega)
  have h₃ := large_block hn hf (x := z) (by omega)
  rcases (show P.level y = P.level x ∨ P.level z = P.level x ∨ P.level z = P.level y
    by omega) with he|he|he
  · exact .inl (mem_block.mp ((h₁.2.2 _).mpr ⟨he, h₂.2.1⟩))
  · exact .inr (.inl (mem_block.mp ((h₁.2.2 _).mpr ⟨he, h₃.2.1⟩)))
  · exact .inr (.inr (mem_block.mp ((h₂.2.2 _).mpr ⟨he, h₃.2.1⟩)))

theorem distinguish (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + 2 ≤ (block G y).card)
    (hl : P.level x < P.level y) :
    (∀ v, x = v ∨ G x v → y = v ∨ G y v) ∧
      ∃ v, (y = v ∨ G y v) ∧ ¬ (x = v ∨ G x v) := by
  obtain ⟨hi, hc, _⟩ := large_block hn hf hy
  have he := (P.internal (large_block hn hf hx).1).2.2
  constructor
  · intro v hv
    apply or_iff_not_imp_left.mpr
    refine fun hne => hc.1 v ⟨hne, ?_⟩
    rcases hv with h|h
    · subst v; omega
    · have := (hf _ _ h).2
      omega
  · obtain ⟨v, hv⟩ := P.following hi
    refine ⟨v, or_iff_not_imp_left.mpr (fun hne => hc.1 v ⟨hne, hv.le⟩), ?_⟩
    rintro (e|h)
    · subst v; omega
    · have := (hf _ _ h).2
      omega

end PositiveDiameter
