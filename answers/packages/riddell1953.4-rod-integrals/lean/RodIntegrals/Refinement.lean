module

public import RodIntegrals.Defs

/-! Stable sorting of mesh residues and ranks. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


def keyed (w : Bins n q) (i : Fin n) : Fin q ×ₗ Fin n := toLex (w i, i)

theorem keyed_injective (w : Bins n q) : Function.Injective (keyed w) := by
  intro i j h
  exact congrArg (fun z => (ofLex z).2) h

def orderKey (w : Bins n q) : Fin n ≃o Set.range (keyed w) :=
  Fintype.orderIsoFinOfCardEq _ (by
    rw [← Fintype.card_congr (Equiv.ofInjective _ (keyed_injective w)), Fintype.card_fin])

/-- Stable sorting ranks for a word in the residue alphabet. -/
def sortRank (w : Bins n q) : Ranks n :=
  (Equiv.ofInjective _ (keyed_injective w)).trans (orderKey w).symm.toEquiv

theorem sortRank_lt (w : Bins n q) (i j : Fin n) :
    sortRank w i < sortRank w j ↔ w i < w j ∨ w i = w j ∧ i < j := by
  change (orderKey w).symm _ < (orderKey w).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]
  change toLex (w i, i) < toLex (w j, j) ↔ _
  exact Prod.Lex.toLex_lt_toLex

private theorem threshold_iff (x y : ℕ) (i j : Fin q) (P : Prop) :
    (q * x + i.val ≤ q * y + j.val + q ∧
      (q * x + i.val = q * y + j.val + q → P)) ↔
    (x ≤ y + 1 ∧ (x = y + 1 → i < j ∨ i = j ∧ P)) := by
  by_cases h : x ≤ y
  · have hmul := Nat.mul_le_mul_left q h
    have hlt : q * x + i.val < q * y + j.val + q := by omega
    simp [hlt.le, ne_of_lt hlt, show x ≤ y + 1 by omega, show x ≠ y + 1 by omega]
  by_cases he : x = y + 1
  · rw [he, Nat.mul_add, Nat.mul_one]
    by_cases hp : P <;> simp [hp] <;> omega
  have hm := Nat.mul_le_mul_left q (show y + 2 ≤ x by omega)
  rw [Nat.mul_add, Nat.mul_two] at hm
  have hlt : q * y + j.val + q < q * x + i.val := by omega
  simp [not_le.mpr hlt, show ¬ x ≤ y + 1 by omega]

/-- A fine order and its word in rank order determine the coarse order. -/
theorem refinement_iff (G : SimpleGraph (Fin n)) (o : Fin n)
    (h : Heights n) (w : Bins n q) (ρ : Ranks n) :
    Refined G o h (w ∘ ρ) ρ ↔ Chamber G o h (ρ.trans (sortRank w)) := by
  unfold Refined Chamber Compatible
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => ?_
  simp only [mesh, Function.comp_apply, Equiv.trans_apply, sortRank_lt]
  exact imp_congr_right fun _ => threshold_iff _ _ _ _ _

/-- For a fixed word in fractional-rank order there are exactly as many
admissible height and rank choices as at unit mesh. -/
theorem word_count (G : SimpleGraph (Fin n)) (o : Fin n) (w : Bins n q) :
    (∑ h : Heights n, ∑ ρ : Ranks n, if Refined G o h (w ∘ ρ) ρ then (1 : ℝ) else 0) =
      count G o := by
  unfold count
  apply sum_congr rfl
  intro h _
  let e : Ranks n ≃ Ranks n :=
    ⟨fun ρ => ρ.trans (sortRank w), fun π => π.trans (sortRank w).symm,
      by intro ρ; ext i; simp, by intro π; ext i; simp⟩
  simp_rw [refinement_iff]
  exact Equiv.sum_comp e (fun π => if Chamber G o h π then (1 : ℝ) else 0)

end

end RodIntegrals
