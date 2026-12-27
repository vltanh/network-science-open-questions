module

public import BalanceThresholds.Gains

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E G : Type} (N : Network V E G) [Fintype E] [Group G] [DecidableEq E]

variable {J S : Finset E} {x y : V → G} {e : E} {k : ℕ}

theorem recovered_iff :
    e ∈ N.recovered J x y ↔
      (e ∈ N.satisfied y ∧ e ∉ N.satisfied x) ∧ N.Linked J (N.src e) (N.dst e) := by
  classical
  simp [recovered]

theorem linked_of_maximal (mx : MaxOn N.satisfied S J) (he : e ∈ S \ J) :
    N.Linked J (N.src e) (N.dst e) := by
  obtain ⟨x, hx⟩ := mx.2.1
  by_contra sep
  have sub := mx.1
  have forced' := mx.forces (by grind) (N.can_join hx sep) (by grind)
  exact (mem_sdiff.mp he).2 (forced' (mem_insert_self _ _))

theorem maximal_recovered (hx : J ⊆ N.satisfied x) (y : V → G) :
    MaxOn N.satisfied (J ∪ N.recovered J x y) J := by
  refine ⟨subset_union_left, ⟨x, hx⟩, ?_⟩
  intro z hz d hd
  obtain ⟨mem, sat⟩ := mem_inter.mp hd
  rcases mem_union.mp mem with hj | gain
  · exact hj
  · obtain ⟨⟨_, fail⟩, link⟩ := N.recovered_iff.mp gain
    exact (fail (N.forced hx hz link sat)).elim

/-- Internal recoveries under a single release characterize all unit
    obstructions. See `thm:load`. -/
theorem single_iff_load (hk : 1 ≤ k) :
    Single N.satisfied k ↔ N.LoadBound k := by
  constructor
  · intro h J e x y hx hy
    have incl : (J ∪ N.recovered J x y).erase e ⊆ N.satisfied y := by
      intro d hd
      obtain ⟨ne, mem⟩ := mem_erase.mp hd
      rcases mem_union.mp mem with hj | gain
      · exact hy (mem_erase.mpr ⟨ne, hj⟩)
      · exact (N.recovered_iff.mp gain).1.1
    have bound := h _ _ e (N.maximal_recovered hx y) ⟨y, incl⟩
    apply le_trans (card_le_card ?_) bound
    exact fun _ hd => mem_sdiff.mpr ⟨mem_union_right _ hd,
      fun hj => (N.recovered_iff.mp hd).1.2 (hx hj)⟩
  · intro h S J e mx hf
    obtain ⟨x, hx⟩ := mx.2.1
    obtain ⟨y, hy⟩ := hf
    have sub := mx.1
    by_cases ej : e ∈ J
    · have bound := h J e x y hx (by grind)
      apply le_trans (card_le_card ?_) bound
      intro d hd
      have bad := mx.2.2 x hx
      exact N.recovered_iff.mpr ⟨by grind, N.linked_of_maximal mx hd⟩
    · have forced' := mx.2.2 y (by grind)
      exact (card_le_one.mpr (by grind)).trans hk

/-- The single release test is necessary and sufficient for a bound over
    arbitrary chains and nonnegative layer widths. See `cor:network`. -/
theorem weighted_iff_load (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.LoadBound k :=
  (factor_iff hk).trans (N.single_iff_load hk)

end BalanceThresholds.Network
