module

public import BalanceThresholds.Parity

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [Fintype E] [DecidableEq E]

/-- If threshold integration is exact, a smallest overlapping pair of signed
    obstructions would give a third obstruction with even loss. See `thm:overlap`. -/
theorem disjoint_of_single (one : Single N.satisfied 1) (C D : Finset E)
    (hc : Obstruction N.satisfied C) (hd : Obstruction N.satisfied D)
    (ne : C ≠ D) : Disjoint C D := by
  generalize eq : C ∪ D = S
  induction S using Finset.strongInductionOn generalizing C D with
  | _ S ih =>
    rw [disjoint_left]
    intro e ec ed
    obtain ⟨Z, sub, hz⟩ := minimal_conflict (eliminate one hc hd ne e)
    have cz : C ≠ Z := by grind
    have dz : D ≠ Z := by grind
    have fullC : C ∪ Z = S := by
      by_contra wrong
      have smaller : C ∪ Z ⊂ S := ⟨by grind, fun h => wrong (Subset.antisymm (by grind) h)⟩
      have disj := disjoint_left.mp (ih _ smaller C Z hc hz cz rfl)
      exact hz.1 (hd.2 _ ⟨by grind, by grind⟩)
    have fullD : D ∪ Z = S := by
      by_contra wrong
      have smaller : D ∪ Z ⊂ S := ⟨by grind, fun h => wrong (Subset.antisymm (by grind) h)⟩
      have disj := disjoint_left.mp (ih _ smaller D Z hd hz dz rfl)
      exact hz.1 (hc.2 _ ⟨by grind, by grind⟩)
    have ncd := hc.separate hd ne
    obtain ⟨x, ok⟩ := hc.2 (C ∩ D) ⟨inter_subset_left, by grind⟩
    have split : Z \ N.satisfied x = (C \ N.satisfied x) ∪ (D \ N.satisfied x) := by
      ext; grind
    have apart : Disjoint (C \ N.satisfied x) (D \ N.satisfied x) := by
      rw [disjoint_left]; grind
    have oddC := N.odd_loss hc x
    have oddD := N.odd_loss hd x
    have oddZ := N.odd_loss hz x
    rw [split, card_union_of_disjoint apart] at oddZ
    omega

/-- Exactness for every calibration holds precisely for pairwise disjoint
    minimal infeasible edge sets. See `thm:exact`. -/
theorem exact_iff :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w = area N.satisfied C w) ↔
    ∀ A B, Obstruction N.satisfied A → Obstruction N.satisfied B → A ≠ B → Disjoint A B := by
  constructor
  · intro eq
    apply N.disjoint_of_single
    apply (factor_iff (le_refl 1)).mp
    intro C w ch pos
    simp [eq C w ch pos]
  · intro disj C w ch pos
    have h := factor_bound (le_refl 1) (single_of_disjoint disj) ch pos
    simpa using le_antisymm (show optimum N.satisfied C w ≤ area N.satisfied C w by
      simpa using h.2) h.1

end BalanceThresholds.Network
