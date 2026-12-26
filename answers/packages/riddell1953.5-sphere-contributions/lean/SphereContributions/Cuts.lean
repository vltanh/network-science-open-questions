module

public import SphereContributions.Defs

/-! Inclusion-exclusion for a fixed edge count. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {E : Type} [DecidableEq E]

private theorem allowed (A : Finset E) (S : Finset (Finset E)) (m : ℕ) :
    (Nat.choose #(A \ S.biUnion id) m : ℤ) =
    ∑ H ∈ A.powersetCard m, if Disjoint (S.biUnion id) H then 1 else 0 := by
  rw [sum_boole, ← card_powersetCard]
  congr 2
  ext H
  simp only [mem_powersetCard, mem_filter, subset_sdiff, disjoint_comm (a := H)]
  tauto

private theorem cancel (H : Finset E) (D : Finset (Finset E)) :
    (∑ S ∈ D.powerset,
        (-1 : ℤ) ^ #S * (if Disjoint (S.biUnion id) H then 1 else 0)) =
    if hits D H then 1 else 0 := by
  let missed := D.filter fun C => Disjoint C H
  have eq : (D.powerset.filter fun S => Disjoint (S.biUnion id) H) = missed.powerset := by
    ext S
    simp only [mem_powerset, mem_filter, disjoint_biUnion_left, id_eq, missed]
    constructor
    · rintro ⟨h,d⟩ C hC
      exact mem_filter.mpr ⟨h hC, d C hC⟩
    · intro h
      exact ⟨fun _ hC => (mem_filter.mp (h hC)).1, fun _ hC => (mem_filter.mp (h hC)).2⟩
  have hm : missed = ∅ ↔ hits D H := filter_eq_empty_iff
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, eq, sum_powerset_neg_one_pow_card]
  simp only [hm]

/-- The signed binomial formula counts exactly the hitting m-subsets. -/
theorem cuts_exact (A : Finset E) (D : Finset (Finset E)) (m : ℕ) :
    cutCount A D m = (#((A.powersetCard m).filter (hits D)) : ℤ) := by
  simp only [cutCount, allowed, mul_sum]
  rw [sum_comm]
  simp_rw [cancel]
  rw [sum_boole]

/-- The available edge count is the sum of the pinned feasibility indicators. -/
theorem count_available {n : ℕ} (x : Positions n) (m : ℕ) :
    (cutCount (available x) (cuts n) m : ℝ) =
      ∑ H ∈ stars n m, if x ∈ region H 1 then 1 else 0 := by
  rw [cuts_exact, sum_boole, Int.cast_natCast]
  congr 2
  ext H
  simp only [mem_filter, mem_powersetCard, available, stars]
  constructor
  · rintro ⟨⟨hs,hm⟩,hd⟩
    exact ⟨⟨⟨fun _ h => (mem_filter.mp (hs h)).1, hm⟩, hd⟩,
      fun _ h => (mem_filter.mp (hs h)).2⟩
  · rintro ⟨⟨⟨hs,hm⟩,hd⟩,hx⟩
    exact ⟨⟨fun e h => mem_filter.mpr ⟨hs h, hx e h⟩, hm⟩, hd⟩

end

end SphereContributions
