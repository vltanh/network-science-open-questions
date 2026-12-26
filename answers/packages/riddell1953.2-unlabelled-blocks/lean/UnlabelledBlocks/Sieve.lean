module

public import UnlabelledBlocks.Cycles

/-! Inclusion and exclusion on missed cuts, followed by averaging over relabellings. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G A : Type} [Group G] [Fintype G] [DecidableEq A] [MulAction G A]

theorem cut_indicator (D : Finset (Finset A)) (X : Finset A) :
    (if Hits D X then (1 : ℤ) else 0) =
      ∑ F ∈ D.powerset, (-1 : ℤ) ^ #F * (if ∀ d ∈ F, Disjoint d X then 1 else 0) := by
  let f (d : Finset A) : ℤ := if Disjoint d X then -1 else 0
  have h (d : Finset A) : (if ¬Disjoint d X then (1 : ℤ) else 0) = 1 + f d := by
    by_cases hd : Disjoint d X <;> simp [hd, f]
  calc
    _ = ∏ d ∈ D, if ¬Disjoint d X then (1 : ℤ) else 0 := by
      rw [prod_boole]
      unfold Hits
      by_cases hh : ∀ d ∈ D, ¬Disjoint d X
      · rw [ite_eq_left hh, ite_eq_left hh]
      · rw [ite_eq_right hh, ite_eq_right hh]
    _ = ∏ d ∈ D, (1 + f d) := prod_congr rfl (fun d _ => h d)
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun F _ => ?_
      simp only [f, prod_ite_zero, prod_const, mul_ite, mul_one, mul_zero]

private theorem fixed_sieve (g : G) (E : Finset A) (hE : g • E = E)
    (D : Finset (Finset A)) (m : ℕ) :
    (#{X ∈ (E.powersetCard m).filter (Hits D) | g • X = X} : ℤ) =
      ∑ F ∈ D.powerset, (-1 : ℤ) ^ #F * #(selections g E F m) := by
  let W := {X ∈ E.powersetCard m | g • X = X}
  have swap : {X ∈ (E.powersetCard m).filter (Hits D) | g • X = X} = W.filter (Hits D) := by
    simp only [W, filter_filter, and_comm]
  rw [swap, ← sum_boole]
  simp only [cut_indicator]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_boole, selection_coefficient _ _ hE]
  simp only [W, filter_filter]

/-- A fixed-size hitting condition stable under the group gives a signed
sum of orbit-product coefficients. The cut family need not be irredundant. -/
theorem orbit_sieve (G : Type) [Group G] [Fintype G] [MulAction G A]
    (E : Finset A) (hE : ∀ g : G, g • E = E)
    (D : Finset (Finset A)) (hD : ∀ g : G, ∀ X, Hits D X → Hits D (g • X))
    (m : ℕ) :
    (#(((E.powersetCard m).filter (Hits D)).image (copies G)) : ℤ) * Fintype.card G =
      ∑ g : G, ∑ F ∈ D.powerset, (-1 : ℤ) ^ #F * #(selections g E F m) := by
  have stable (g : G) (X : Finset A) (hX : X ∈ (E.powersetCard m).filter (Hits D)) :
      g • X ∈ (E.powersetCard m).filter (Hits D) := by
    obtain ⟨he, hd⟩ := mem_filter.mp hX
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, hD g X hd⟩
    · exact (smul_finset_subset_smul_finset_iff.mpr hsub :
        g • X ⊆ g • E).trans (hE g).subset
    · rw [card_smul_finset, hcard]
  rw [← Nat.cast_mul, orbit_average G _ stable, Nat.cast_sum]
  exact sum_congr rfl fun g _ => fixed_sieve g E (hE g) D m

end

end UnlabelledBlocks
