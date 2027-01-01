module

public import Triples.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

private lemma diagonal (s : ℕ)
    (w : Pairings (index s) (index s) (fun i => 2*index s i)) :
    w.val = (Equiv.refl _, Equiv.refl _) := by
  obtain ⟨⟨p, q⟩, hw⟩ := w
  have both (i : Fin s) : p i = i ∧ q i = i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hp : i ≤ p i := by
        by_contra! h
        exact h.ne (p.injective (ih (p i) h).1)
      have hq : i ≤ q i := by
        by_contra! h
        exact h.ne (q.injective (ih (q i) h).2)
      have h := hw i
      simp only [index] at h
      constructor <;> apply Fin.ext <;> omega
  exact Prod.ext (Equiv.ext fun i => (both i).1) (Equiv.ext fun i => (both i).2)

/-- The normalization boundary has the identity matching as its unique solution. See `lem:normal`. -/
theorem normal (s : ℕ) :
    Nat.card (Pairings (index s) (index s) (fun i => 2*index s i)) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun w v => Subtype.ext ?_⟩, ?_⟩
  · exact (diagonal s w).trans (diagonal s v).symm
  · exact ⟨(Equiv.refl _, Equiv.refl _), fun i => (two_mul _).symm⟩

end Triples
