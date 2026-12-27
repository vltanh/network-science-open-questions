module

public import BalanceThresholds.Packing

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E G : Type} (N : Network V E G) [DecidableEq E]
  {T S : Finset E} {C : Finset (Finset E)} {d : E}

theorem acyclic_insert (acy : ∀ e ∈ T, ¬ N.Linked (T.erase e) (N.src e) (N.dst e))
    (sep : ¬ N.Linked T (N.src d) (N.dst d)) :
    ∀ e ∈ insert d T, ¬ N.Linked ((insert d T).erase e) (N.src e) (N.dst e) := by
  have hd : d ∉ T := fun h => sep (N.endpoints h)
  intro e he path
  rcases mem_insert.mp he with rfl | mem
  · rw [erase_insert hd] at path
    exact sep path
  have hne : e ≠ d := by grind
  have h : ((insert d T).erase e).erase d = T.erase e := by ext; grind
  have lost : ¬ N.Linked (((insert d T).erase e).erase d) (N.src e) (N.dst e) := by
    rw [h]
    exact acy e mem
  have left := N.meets_removed path lost
  have right := N.meets_removed (.symm _ _ path) (e := d) (fun p => lost (.symm _ _ p))
  rw [h] at left right
  have up {a b : V} (p : N.Linked (T.erase e) a b) : N.Linked T a b :=
    N.lift_path (fun _ he => N.endpoints (mem_of_mem_erase he)) p
  have cross := N.endpoints mem
  rcases left with l | l <;> rcases right with r | r
  · exact acy e mem (.trans _ _ _ l (.symm _ _ r))
  · exact sep (.trans _ _ _ (.symm _ _ (up l)) (.trans _ _ _ cross (up r)))
  · exact sep (.trans _ _ _ (.symm _ _ (up r)) (.trans _ _ _ (.symm _ _ cross) (up l)))
  · exact acy e mem (.trans _ _ _ l (.symm _ _ r))

theorem extend_acyclic (acy : ∀ e ∈ T, ¬ N.Linked (T.erase e) (N.src e) (N.dst e))
    (sub : T ⊆ S) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∧ (∀ e ∈ U, ¬ N.Linked (U.erase e) (N.src e) (N.dst e)) ∧
      ∀ d ∈ S, N.Linked U (N.src d) (N.dst d) := by
  classical
  let F := S.powerset.filter fun U =>
    T ⊆ U ∧ ∀ e ∈ U, ¬ N.Linked (U.erase e) (N.src e) (N.dst e)
  obtain ⟨U, hu, most⟩ := F.exists_max_image card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr sub, Subset.rfl, acy⟩⟩
  obtain ⟨mem, tu, good⟩ := mem_filter.mp hu
  have us := mem_powerset.mp mem
  refine ⟨U, tu, us, good, fun d hd => ?_⟩
  by_contra sep
  have outside : d ∉ U := fun h => sep (N.endpoints h)
  have step := most (insert d U) (mem_filter.mpr
    ⟨mem_powerset.mpr (by grind), by grind, N.acyclic_insert good sep⟩)
  rw [card_insert_of_notMem outside] at step
  exact Nat.not_succ_le_self _ step

theorem grow (chain : Nested C) :
    ∃ T, (∀ e ∈ T, ¬ N.Linked (T.erase e) (N.src e) (N.dst e)) ∧
      N.Prefix T C ∧ ∀ S, (∀ U ∈ C, U ⊆ S) → T ⊆ S := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨S, hs, big⟩ := C.exists_max_image card ne
      have sub : ∀ U ∈ C, U ⊆ S := by
        intro U hu
        rcases chain U hu S hs with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (big U hu)).ge
      have next : Nested (C.erase S) :=
        fun A hA B hB => chain _ (mem_of_mem_erase hA) _ (mem_of_mem_erase hB)
      obtain ⟨T, acy, hp, above⟩ := ih _ (erase_ssubset hs) next
      obtain ⟨U, tu, us, good, span⟩ := N.extend_acyclic acy
        (above S (fun A ha => sub A (mem_of_mem_erase ha)))
      refine ⟨U, good, ?_, fun A h => us.trans (h S hs)⟩
      intro A ha d hd
      by_cases eq : A = S
      · subst A
        rw [inter_eq_left.mpr us]
        exact span d hd
      apply N.lift_path _ (hp A (mem_erase.mpr ⟨eq, ha⟩) d hd)
      intro e he
      exact N.endpoints (by grind)
    · exact ⟨∅, by simp, fun _ h => (ne ⟨_, h⟩).elim, fun _ _ => empty_subset _⟩

variable [Fintype E]

/-- A forest can span all layers simultaneously. See `lem:greedy`. -/
theorem prefix_forest (chain : Nested C) :
    ∃ T, N.Forest T ∧ N.Prefix T C := by
  have next : Nested (insert univ C) := by
    intro A ha B hb
    rcases mem_insert.mp ha with rfl | a
    · exact Or.inr (subset_univ _)
    rcases mem_insert.mp hb with rfl | b
    · exact Or.inl (subset_univ _)
    exact chain A a B b
  obtain ⟨T, acy, hp, _⟩ := N.grow next
  refine ⟨T, ⟨fun d => ?_, acy⟩, fun S hs => hp S (mem_insert_of_mem hs)⟩
  simpa using hp univ (mem_insert_self _ _) d (mem_univ d)

end BalanceThresholds.Network
