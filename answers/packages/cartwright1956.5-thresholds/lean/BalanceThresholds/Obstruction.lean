module

public import BalanceThresholds.Bond

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E] {keep : X → Finset E} {S J C D : Finset E}

/-- An inclusion-minimal infeasible subsystem. -/
def Obstruction (keep : X → Finset E) (C : Finset E) : Prop :=
  ¬ Fits keep C ∧ ∀ A, A ⊂ C → Fits keep A

omit [DecidableEq E] in
theorem minimal_conflict (h : ¬ Fits keep S) : ∃ C ⊆ S, Obstruction keep C := by
  classical
  let F := S.powerset.filter (fun A => ¬ Fits keep A)
  obtain ⟨C, hc, minC⟩ := F.exists_min_image card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hs, bad⟩ := mem_filter.mp hc
  have cs := mem_powerset.mp hs
  refine ⟨C, cs, bad, fun A ac => ?_⟩
  by_contra no
  exact (card_lt_card ac).not_ge (minC A (mem_filter.mpr
    ⟨mem_powerset.mpr (ac.1.trans cs), no⟩))

omit [DecidableEq E] in
theorem Obstruction.separate (hc : Obstruction keep C) (hd : Obstruction keep D)
    (ne : C ≠ D) : ¬ C ⊆ D := by
  intro sub
  exact hc.1 (hd.2 _ ⟨sub, fun h => ne (Subset.antisymm sub h)⟩)

theorem Obstruction.hit (hc : Obstruction keep C) (sub : C ⊆ S) (fit : Fits keep J) :
    ∃ d ∈ C, d ∈ S \ J := by
  obtain ⟨d, hd, no⟩ := not_subset.mp (show ¬ C ⊆ J from fun h => hc.1 (fit.mono h))
  exact ⟨_, hd, mem_sdiff.mpr ⟨sub hd, no⟩⟩

/-- If one deletion always costs at most one in each minimal repair, distinct
    obstructions can eliminate a shared element. See `lem:eliminate`. -/
theorem eliminate [Fintype E] (one : Single keep 1) (hc : Obstruction keep C)
    (hd : Obstruction keep D) (ne : C ≠ D) (e : E) :
    ¬ Fits keep ((C ∪ D).erase e) := by
  intro fit
  have ncd := hc.separate hd ne
  have good : Fits keep (C ∩ D) := hc.2 _ ⟨inter_subset_left, by grind⟩
  obtain ⟨A, ha, mx⟩ := maximal_extension (show C ∩ D ⊆ C ∪ D by grind) good
  obtain ⟨i, hi, hi'⟩ := hc.hit (subset_union_left (s₂ := D)) mx.2.1
  obtain ⟨j, hj, hj'⟩ := hd.hit (subset_union_right (s₁ := C)) mx.2.1
  have eq := card_le_one.mp (one _ _ e mx fit) i hi' j hj'
  exact (mem_sdiff.mp hi').2 (ha (mem_inter.mpr ⟨hi, eq.symm ▸ hj⟩))

theorem blocked_conflict (mx : MaxOn keep S J) {d : E} (hd : d ∈ S \ J) :
    ∃ C ⊆ insert d J, Obstruction keep C ∧ d ∈ C := by
  have sub := mx.1
  have blocked : ¬ Fits keep (insert d J) := by
    intro h
    have := mx.forces (by grind) h (by grind)
    grind
  obtain ⟨C, hc, bad⟩ := minimal_conflict blocked
  exact ⟨_, hc, bad, by
    by_contra no
    exact bad.1 (mx.2.1.mono (by grind))⟩

/-- Disjoint obstructions imply exact threshold integration.
    See `lem:disjoint`. -/
theorem single_of_disjoint
    (disj : ∀ C D, Obstruction keep C → Obstruction keep D → C ≠ D → Disjoint C D) :
    Single keep 1 := by
  intro S J e mx fit
  by_contra! many
  obtain ⟨d, hd, f, hf, ne⟩ := one_lt_card.mp many
  obtain ⟨C, hc, badC, dc⟩ := blocked_conflict mx hd
  obtain ⟨D, hd', badD, fd⟩ := blocked_conflict mx hf
  have sub := mx.1
  have ec : e ∈ C := by
    by_contra no
    exact badC.1 (fit.mono (by grind))
  have ed : e ∈ D := by
    by_contra no
    exact badD.1 (fit.mono (by grind))
  exact disjoint_left.mp (disj _ _ badC badD (by grind)) ec ed

end BalanceThresholds
