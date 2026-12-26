module

public import PositiveDiameter.Defect

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {G : V → V → Prop} {n : ℕ} {P : Profile V n} {x y z : V}

lemma Twins.refl (G : V → V → Prop) (x : V) : Twins G x x :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

lemma Twins.symm (h : Twins G x y) : Twins G y x :=
  ⟨fun v => (h.1 v).symm, fun v => (h.2 v).symm⟩

lemma Twins.trans (h : Twins G x y) (h' : Twins G y z) : Twins G x z :=
  ⟨fun v => (h.1 v).trans (h'.1 v), fun v => (h.2 v).trans (h'.2 v)⟩

lemma Twins.adj (h : Twins G x y) (he : x ≠ y) : G x y :=
  ((h.1 y).mpr (.inl rfl)).resolve_left he

lemma Profile.previous (hi : 0 < P.level x ∧ P.level x < n) :
    ∃ v, P.level v + 1 = P.level x := by
  by_cases he : P.level x = 1
  · exact ⟨P.root, by rw [P.initial, he]⟩
  obtain ⟨v, hv⟩ := P.filled (P.level x - 1) (by omega) (by omega)
  exact ⟨v, by omega⟩

lemma Profile.following (hi : 0 < P.level x ∧ P.level x < n) :
    ∃ v, P.target v = P.level x + 1 := by
  by_cases he : P.level x + 1 = n
  · exact ⟨P.terminal, P.terminal_target.trans he.symm⟩
  obtain ⟨v, hv⟩ := P.filled (P.level x + 1) (by omega) (by omega)
  have ht := (internal (P := P) (x := v) (by omega)).2.2
  exact ⟨v, ht.trans hv⟩

lemma clean_level (hn : 3 ≤ n) (hf : P.Fits G) (hi : 0 < P.level x ∧ P.level x < n)
    (hc : P.Clean G x) (h : Twins G x y) : P.level y = P.level x := by
  by_cases he : x = y
  · rw [he]
  have hx := (P.internal hi).2.2
  have hy : P.target y = P.level y := by
    by_cases hw : y = P.terminal
    · subst y
      rw [P.terminal_target]
      by_cases hd : P.terminal = P.root
      · have h₁ := (hf _ _ (h.adj he)).2
        have h₂ := (hf _ _ (h.symm.adj (Ne.symm he))).2
        rw [P.terminal_target] at h₁
        rw [hd, P.initial] at h₂
        omega
      · exact (P.finalLevel hd).symm
    · simp [Profile.target, hw]
  obtain ⟨v, hv⟩ := P.previous hi
  obtain ⟨u, hu⟩ := P.following hi
  have hvx : v ≠ x := by intro e; subst v; omega
  have hxu : x ≠ u := by intro e; subst u; omega
  have h₁ := (h.2 v).mp (.inr (hc.2 v ⟨hvx, by omega⟩))
  have h₂ := (h.1 u).mp (.inr (hc.1 u ⟨hxu, by omega⟩))
  have hb : P.level y ≤ P.level x := by
    rcases h₁ with e|a
    · rw [e]; omega
    · have := (hf _ _ a).2
      omega
  rcases h₂ with e|a
  · subst u; omega
  · have := (hf _ _ a).2
    omega

theorem clean_class (hn : 3 ≤ n) (hf : P.Fits G)
    (hi : 0 < P.level x ∧ P.level x < n) (hc : P.Clean G x) :
    Twins G x y ↔ P.level y = P.level x ∧ P.Clean G y := by
  have hx := (P.internal hi).2.2
  constructor
  · intro h
    have he := clean_level hn hf hi hc h
    have hy := (P.internal (x := y) (by omega)).2.2
    refine ⟨he, ?_, ?_⟩
    · rintro v ⟨hne, hl⟩
      apply (Or.resolve_left · hne)
      apply (h.1 v).mp
      exact or_iff_not_imp_left.mpr fun h => hc.1 v ⟨h, by omega⟩
    · rintro v ⟨hne, hl⟩
      apply (Or.resolve_left · hne.symm)
      apply (h.2 v).mp
      exact or_iff_not_imp_left.mpr fun h => hc.2 v ⟨Ne.symm h, by omega⟩
  · rintro ⟨he, hc'⟩
    have hy := (P.internal (x := y) (by omega)).2.2
    constructor
    · intro v
      constructor
      · intro h
        apply or_iff_not_imp_left.mpr
        refine fun hne => hc'.1 v ⟨hne, ?_⟩
        rcases h with h|h
        · subst v; omega
        · have := (hf _ _ h).2
          omega
      · intro h
        apply or_iff_not_imp_left.mpr
        refine fun hne => hc.1 v ⟨hne, ?_⟩
        rcases h with h|h
        · subst v; omega
        · have := (hf _ _ h).2
          omega
    · intro v
      constructor
      · intro h
        apply or_iff_not_imp_left.mpr
        refine fun hne => hc'.2 v ⟨Ne.symm hne, ?_⟩
        rcases h with h|h
        · subst v; omega
        · have := (hf _ _ h).2
          omega
      · intro h
        apply or_iff_not_imp_left.mpr
        refine fun hne => hc.2 v ⟨Ne.symm hne, ?_⟩
        rcases h with h|h
        · subst v; omega
        · have := (hf _ _ h).2
          omega

variable [Fintype V]

lemma mem_block : y ∈ block G x ↔ Twins G x y := by simp [block]

lemma Twins.block_eq (h : Twins G x y) : block G x = block G y := by
  ext v
  rw [mem_block, mem_block]
  exact ⟨h.symm.trans, h.trans⟩

end PositiveDiameter
