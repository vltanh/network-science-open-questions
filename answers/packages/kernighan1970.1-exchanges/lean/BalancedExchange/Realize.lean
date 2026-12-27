module

public import BalancedExchange.Bridge

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

theorem request (p : V → Option B) (X : Finset V) (i : B) :
    ∃ j, Low p X j ∧ (i = j ∨ tally p X j < tally p X i) := by
  by_cases h : Low p X i
  · exact ⟨i, h, Or.inl rfl⟩
  obtain ⟨j, hj⟩ := getLow p X
  exact ⟨j, hj, Or.inr (lt_of_not_ge fun le => h fun t => le.trans (hj t))⟩

/-- From equitable full colors a prescribed trade admits an equitable realization
    within the stated distance. See `thm:realize`. -/
theorem realize_uniform (lam : Hierarchy L) (hp : Uniform p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Uniform r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by
  have old : Good L p univ := fun S hs _ => even S hs
  obtain ⟨X, Y, rx, ry, ux, vy, dis, parts⟩ := fork lam (show u ≠ v by grind)
  obtain ⟨i, r, high, lr, rv, er, right, minus, cr⟩ :=
    removal lam (old.sub (subset_univ Y)) (ry.even old (subset_univ _)) vy hv
  obtain ⟨j, low, tie⟩ := request p X i
  obtain ⟨q, lq, qu, eq, left, plus, cq⟩ :=
    insertion lam (old.sub (subset_univ X)) (rx.even old (subset_univ _)) ux hu low
  have tr := transfer_trade ux vy dis qu rv eq er
  have ok := fun S hs => transfer_good parts dis old lr left right (S := S) hs
  have move := transfer_shift dis lq lr plus minus
  have loc : LocalTo p (glue X q r) (X ∪ Y) := by
    intro x hx
    simp [glue, show x ∉ X by grind, lr x (by grind)]
  have budget := glue_edits p q r X
  have sum : tally p X i + tally p Y i ≤ n := by
    rw [← hp.full i]
    unfold tally
    rw [← count_union _ _ dis]
    exact count_mono _ _ (subset_univ _)
  rcases tie with rfl | lt
  · refine ⟨_, hp.transfer (move.enlarge loc (subset_univ _)), tr, ?_, ?_⟩
    · intro S hs
      by_cases incl : X ∪ Y ⊆ S
      · exact (move.enlarge loc incl).stay (even S hs)
      · exact ok S hs incl
    · omega
  · have sur : tally p (X ∪ Y) j < tally p (X ∪ Y) i := by
      have le := high j
      unfold tally at *
      rw [count_union _ _ dis, count_union _ _ dis]
      omega
    have cover : ∀ S ∈ L, S ⊆ X ∪ Y ∨ Disjoint S (X ∪ Y) ∨ X ∪ Y ⊆ S := by
      intro S hs
      rcases parts S hs with hx | hy | other
      · exact Or.inl (hx.trans subset_union_left)
      · exact Or.inl (hy.trans subset_union_right)
      · exact Or.inr other
    obtain ⟨t, ht, trade, full, cost⟩ := bridge lam hp old hu hv (mem_union_left Y ux)
      cover tr loc ok move sur (by omega)
    exact ⟨t, ht, trade, fun S hs => full S hs (subset_univ _), cost⟩

theorem realize (lam : Hierarchy L) (hp : Reserved p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Reserved r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by
  obtain ⟨r, rows, tr, ok, cap⟩ := realize_uniform lam (show Uniform p n from hp.2) even hu hv
  refine ⟨r, ⟨?_, rows⟩, tr, ok, cap⟩
  rw [tr, card_insert_of_notMem (by simp [in_block, hv]),
    card_erase_add_one (in_block.mpr hu)]
  exact hp.1

end BalancedExchange
