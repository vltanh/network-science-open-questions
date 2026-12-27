module

public import BalanceThresholds.Forest

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E G : Type} (N : Network V E G) [DecidableEq E]
  {T : Finset E} {e d : E}

omit [DecidableEq E] in
theorem propagate (P : V → Prop)
    (h : ∀ f ∈ T, P (N.src f) ↔ P (N.dst f))
    {a b : V} (path : N.Linked T a b) : P a ↔ P b := by
  induction path with
  | rel a b edge =>
    obtain ⟨f, hf, rfl, rfl⟩ := edge
    exact h f hf
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq E] in
theorem through {u a b : V} (edge : N.Linked T a b) :
    N.Linked T u a ↔ N.Linked T u b :=
  ⟨fun p => .trans _ _ _ p edge, fun p => .trans _ _ _ p (.symm _ _ edge)⟩

theorem meets_removed {a b : V} (path : N.Linked T a b)
    (sep : ¬ N.Linked (T.erase e) a b) :
    N.Linked (T.erase e) a (N.src e) ∨ N.Linked (T.erase e) a (N.dst e) := by
  by_contra! away
  apply sep
  have stable : ∀ f ∈ T, N.Linked (T.erase e) a (N.src f) ↔ N.Linked (T.erase e) a (N.dst f) := by
    intro f hf
    by_cases eq : f = e
    · simp only [eq, away.1, away.2]
    · exact N.through (N.endpoints (mem_erase.mpr ⟨eq, hf⟩))
  exact (N.propagate (N.Linked (T.erase e) a) stable path).mp (.refl _)

/-- A chord separated by deleting e has exactly one endpoint on the source
    side of e. See `lem:cut`. -/
theorem crosses {a b : V} (path : N.Linked T a b)
    (sep : ¬ N.Linked (T.erase e) a b) :
    N.Linked (T.erase e) (N.src e) a ↔ ¬ N.Linked (T.erase e) (N.src e) b := by
  constructor
  · exact fun h h' => sep (.trans _ _ _ (.symm _ _ h) h')
  · intro off
    have atB := N.meets_removed (.symm _ _ path) (e := e)
      (fun p => sep (.symm _ _ p))
    have fromB := atB.resolve_left (fun p => off (.symm _ _ p))
    rcases N.meets_removed path sep with p | p
    · exact .symm _ _ p
    · exact (sep (.trans _ _ _ p (.symm _ _ fromB))).elim

variable [Fintype E] [Group G]

/-- Forest equations are simultaneously satisfiable. See `lem:tree`. -/
theorem fit_acyclic (acyclic : ∀ f ∈ T, ¬ N.Linked (T.erase f) (N.src f) (N.dst f)) :
    Fits N.satisfied T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, empty_subset _⟩
  | @insert f T hf ih =>
    obtain ⟨x, hx⟩ := ih (by
      intro d hd path
      apply acyclic d (mem_insert_of_mem hd)
      apply N.lift_path _ path
      intro g hg
      exact N.endpoints (by grind))
    have sep := acyclic f (mem_insert_self _ _)
    rw [erase_insert hf] at sep
    exact N.can_join hx sep

end BalanceThresholds.Network
