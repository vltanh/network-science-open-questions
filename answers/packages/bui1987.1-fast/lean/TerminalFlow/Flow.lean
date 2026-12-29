module

public import TerminalFlow.Seed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TerminalFlow



/-- Residual capacity is the boundary size minus the outgoing net flow. See `lem:sum`. -/
theorem residualSum {E : Type} (C : Finset E) (f : E → ℤ) :
    residual C f = (C.card : ℤ) - ∑ e ∈ C, f e := by
  simp [residual, sum_sub_distrib]

/-- Each available unit edge has residual capacity at most two. See `lem:count`. -/
theorem residualCount {E : Type} (C : Finset E) (f : E → ℤ)
    (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1) :
    residual C f ≤ 2*((openArcs C f).card : ℤ) := by
  unfold residual openArcs
  rw [← nsmul_eq_mul', ← sum_const, sum_filter]
  apply sum_le_sum
  intro i hi
  specialize hf i hi
  split <;> omega

/-- The net flow bound leaves many available boundary edges. See `thm:growth`. -/
theorem growth {E : Type} (C : Finset E) (f : E → ℤ)
    (m g : ℤ) (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1)
    (hm : ∑ e ∈ C, f e ≤ m) (hg : m + g ≤ (C.card : ℤ)) :
    g ≤ 2*((openArcs C f).card : ℤ) := by
  have h := residualCount C f hf
  rw [residualSum] at h
  linarith

/-- Strictly increasing phase lengths fit inside their integer range. See `lem:phases`. -/
theorem phases (a : ℕ → ℤ) (k : ℕ) (l u : ℤ)
    (hl : l ≤ a 0) (hu : a k ≤ u)
    (hi : ∀ i, i < k → a i < a (i+1)) : (k : ℤ)+l ≤ u := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    have h := ih (a k) le_rfl (fun i h => hi i (by omega))
    have hi' := hi k (by omega)
    omega

/-- Three long internal segments lose to the two-segment route. See `lem:detour`. -/
theorem detour (D W x y z : ℝ)
    (hD : 0 < D) (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (hy : y ≥ D-W) (hz : z ≥ D-W) : 2*(D+W) < x+y+z := by
  linarith

/-- A segment in a shortest pair remains in the short-path range. See `lem:segment`. -/
theorem segment (D W x y : ℝ)
    (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (h : x+y ≤ 2*(D+W)) : 20*y ≤ 23*D := by
  linarith

/-- The quarter threshold tolerates fewer than a twelfth of the sample as exceptions. See `thm:vote`. -/
theorem vote (j : ℕ) (P B V : Finset ℕ) (truth : Prop)
    (hp : 4*j ≤ P.card) (hb : B.card < j)
    (h : ∀ i, i ∉ B → (i ∈ V ↔ truth ∧ i ∈ P)) :
    decisions (3*j) V ↔ truth := by
  unfold decisions
  constructor
  · intro good
    by_contra hbad
    have hs : V ⊆ B := by
      intro i hi
      by_contra ho
      exact hbad ((h i ho).mp hi).1
    have hn := card_le_card hs
    omega
  · intro t
    have hs : P ⊆ V ∪ B := by
      intro i hi
      by_cases hB : i ∈ B
      · exact mem_union_right _ hB
      exact mem_union_left _ ((h i hB).mpr ⟨t, hi⟩)
    have hn := (card_le_card hs).trans (card_union_le V B)
    omega

end TerminalFlow
