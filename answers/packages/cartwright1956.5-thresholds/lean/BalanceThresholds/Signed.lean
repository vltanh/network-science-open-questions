module

public import BalanceThresholds.Cut

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [Fintype E] [DecidableEq E]

variable {T : Finset E} {e d : E} {x : V → ℤˣ} {k : ℕ}

theorem negative_iff :
    d ∈ N.negativeThrough T e x ↔
      d ∉ N.satisfied x ∧ ¬ N.Linked (T.erase e) (N.src d) (N.dst d) := by
  classical
  simp [negativeThrough]

/-- Flipping one side of the fundamental cut repairs every negative chord
    through e. See `lem:flip`. -/
theorem flip (tree : N.Forest T) (e : E) (hx : T ⊆ N.satisfied x) :
    ∃ y, T.erase e ⊆ N.satisfied y ∧
      N.negativeThrough T e x ⊆ N.satisfied y \ N.satisfied x := by
  classical
  let P := N.Linked (T.erase e) (N.src e)
  let y := fun a => if P a then -x a else x a
  refine ⟨y, ?_, ?_⟩
  · intro f hf
    have same : P (N.src f) ↔ P (N.dst f) := N.through (N.endpoints hf)
    have eq := (N.satisfies _ _).mp (hx (mem_of_mem_erase hf))
    apply (N.satisfies _ _).mpr
    unfold y
    rw [same]
    split <;> simp [eq]
  · intro d hd
    obtain ⟨fail, sep⟩ := N.negative_iff.mp hd
    have opp : P (N.src d) ↔ ¬ P (N.dst d) := N.crosses (tree.1 d) sep
    have eq := Int.units_ne_iff_eq_neg.mp (mt (N.satisfies x d).mpr fail)
    refine mem_sdiff.mpr ⟨(N.satisfies _ _).mpr ?_, fail⟩
    unfold y
    by_cases p : P (N.dst d) <;> simp [opp, p, eq]

/-- The signed forest test counts precisely the negative fundamental cycles
    through a common forest edge. See `thm:signed`. -/
theorem signed_iff {k : ℕ} :
    N.ForestBound k ↔ N.CongestionBound k := by
  constructor
  · intro bound T e x tree _ hx
    obtain ⟨y, hy, sub⟩ := N.flip tree e hx
    exact (card_le_card sub).trans (bound _ _ _ _ tree hx hy)
  · intro bound T e x y tree hx hy
    by_cases he : e ∈ T
    · apply le_trans (card_le_card ?_) (bound T e x tree he hx)
      intro d hd
      obtain ⟨sat, bad⟩ := mem_sdiff.mp hd
      exact N.negative_iff.mpr ⟨bad, fun link =>
        bad (N.forced ((erase_subset e T).trans hx) hy link sat)⟩
    · rw [erase_eq_of_notMem he] at hy
      have sub : N.satisfied y ⊆ N.satisfied x :=
        fun d hd => N.forced hx hy (tree.1 d) hd
      rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty]
      exact Nat.zero_le _

/-- Exact weighted comparison on a fixed signing. See `cor:congestion`. -/
theorem weighted_iff_congestion (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.CongestionBound k :=
  (factor_iff hk).trans ((N.single_iff_forest hk).trans N.signed_iff)

end BalanceThresholds.Network
