module

public import BalanceThresholds.Load

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E G : Type} (N : Network V E G) [DecidableEq E]

variable {J S T : Finset E} {e : E}

omit [DecidableEq E] in
theorem lift_path (h : ∀ d ∈ J, N.Linked T (N.src d) (N.dst d))
    {a b : V} (p : N.Linked J a b) : N.Linked T a b := by
  induction p with
  | rel a b h' =>
    obtain ⟨d, hd, rfl, rfl⟩ := h'
    exact h d hd
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem thin (sp : N.Spans T) : ∃ U ⊆ T, N.Forest U := by
  classical
  let C := T.powerset.filter N.Spans
  obtain ⟨U, hu, fewest⟩ := C.exists_min_image card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), sp⟩⟩
  obtain ⟨sub, span⟩ := mem_filter.mp hu
  have incl := mem_powerset.mp sub
  refine ⟨U, incl, span, fun e he along => ?_⟩
  have smaller : N.Spans (U.erase e) := by
    intro d
    apply N.lift_path _ (span d)
    intro f hf
    by_cases eq : f = e
    · exact eq.symm ▸ along
    · exact N.endpoints (mem_erase.mpr ⟨eq, hf⟩)
  have h := fewest _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans incl), smaller⟩)
  exact (card_lt_card (erase_ssubset he)).not_ge h

variable [Fintype E] [Group G]

/-- Extend a balanced core while preserving a feasible change of labels.
    See `lem:span`. -/
theorem span_pair (hx : Fits N.satisfied J)
    (hy : Fits N.satisfied (J.erase e ∪ S))
    (linked : ∀ d ∈ S, N.Linked J (N.src d) (N.dst d)) :
    ∃ T, J ⊆ T ∧ N.Spans T ∧ Fits N.satisfied T ∧ Fits N.satisfied (T.erase e ∪ S) := by
  classical
  let C := univ.filter fun T : Finset E =>
    J ⊆ T ∧ Fits N.satisfied T ∧ Fits N.satisfied (T.erase e ∪ S)
  obtain ⟨T, ht, most⟩ := C.exists_max_image card
    ⟨J, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hx, hy⟩⟩
  obtain ⟨sub, tx, ty⟩ := (mem_filter.mp ht).2
  refine ⟨T, sub, ?_, tx, ty⟩
  intro d
  by_contra sep
  have outside : d ∉ T := fun hd => sep (N.endpoints hd)
  have sep' : ¬ N.Linked (T.erase e ∪ S) (N.src d) (N.dst d) := by
    intro path
    apply sep
    apply N.lift_path _ path
    intro f hf
    rcases mem_union.mp hf with a | b
    · exact N.endpoints (mem_of_mem_erase a)
    · exact N.lift_path (fun _ h => N.endpoints (sub h)) (linked _ b)
  obtain ⟨x, eqx⟩ := tx
  obtain ⟨y, eqy⟩ := ty
  have step := most (insert d T) (mem_filter.mpr
    ⟨mem_univ _, by grind, N.can_join eqx sep, (N.can_join eqy sep').mono (by grind)⟩)
  rw [card_insert_of_notMem outside] at step
  exact Nat.not_succ_le_self _ step

/-- It is enough to test spanning forests. See `thm:forest`. -/
theorem single_iff_forest {k : ℕ} (hk : 1 ≤ k) :
    Single N.satisfied k ↔ N.ForestBound k := by
  constructor
  · intro h T e x y tree hx hy
    apply le_trans (card_le_card ?_) ((N.single_iff_load hk).mp h T e x y hx hy)
    exact fun d hd => N.recovered_iff.mpr ⟨mem_sdiff.mp hd, tree.1 d⟩
  · intro h S J e mx fit
    have sub := mx.1
    by_cases ej : e ∈ J
    · obtain ⟨T, jt, sp, ⟨x, hx⟩, ⟨y, hy⟩⟩ := N.span_pair (e := e) (S := S \ J)
        mx.2.1 (fit.mono (by grind)) (fun _ hd => N.linked_of_maximal mx hd)
      obtain ⟨U, ut, forest⟩ := N.thin sp
      have blocked := mx.2.2 x (jt.trans hx)
      have uy : U.erase e ⊆ N.satisfied y := by grind
      have bound := h _ e _ _ forest (ut.trans hx) uy
      exact (card_le_card (show S \ J ⊆ N.satisfied y \ N.satisfied x by grind)).trans bound
    · obtain ⟨y, hy⟩ := fit
      have stop := mx.2.2 y (by grind)
      exact (card_le_one.mpr (by grind)).trans hk

end BalanceThresholds.Network
