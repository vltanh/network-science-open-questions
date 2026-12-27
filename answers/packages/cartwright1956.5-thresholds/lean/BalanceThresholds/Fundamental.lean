module

public import BalanceThresholds.Greedy

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E G : Type} (N : Network V E G) [DecidableEq E]
  {T S : Finset E} {C : Finset (Finset E)} {d f : E}

theorem on_fundamental :
    f ∈ N.fundamental T d ↔
      f = d ∨ f ∈ T ∧ ¬ N.Linked (T.erase f) (N.src d) (N.dst d) := by
  classical
  simp [fundamental]

theorem inside_layer (hp : N.Prefix T C) (hs : S ∈ C) (hd : d ∈ S) :
    N.fundamental T d ⊆ S := by
  intro f hf
  rcases N.on_fundamental.mp hf with rfl | ⟨_, sep⟩
  · exact hd
  by_contra outside
  apply sep
  apply N.lift_path _ (hp S hs d hd)
  intro g hg
  exact N.endpoints (by grind)

variable [Fintype E] [Group G] {x : V → G}

theorem minimal_link (bad : Obstruction N.satisfied S) (hf : f ∈ S) :
    N.Linked (S.erase f) (N.src f) (N.dst f) := by
  by_contra sep
  obtain ⟨y, hy⟩ := bad.2 _ (erase_ssubset hf)
  apply bad.1
  rw [← insert_erase hf]
  exact N.can_join hy sep

theorem fundamental_bad (tree : N.Forest T) (hx : T ⊆ N.satisfied x)
    (fail : d ∉ N.satisfied x) : ¬ Fits N.satisfied (N.fundamental T d) := by
  have blocked : ¬ Fits N.satisfied (insert d T) := by
    rintro ⟨y, hy⟩
    exact fail (N.forced hx (by exact (subset_insert _ _).trans hy) (tree.1 d)
      (hy (mem_insert_self _ _)))
  obtain ⟨A, incl, bad⟩ := minimal_conflict blocked
  intro fits
  apply bad.1
  apply fits.mono
  intro e he
  apply N.on_fundamental.mpr
  rcases mem_insert.mp (incl he) with h | h
  · exact Or.inl h
  refine Or.inr ⟨h, fun path => tree.2 e h ?_⟩
  apply N.lift_path _ (N.minimal_link bad he)
  intro g hg
  rcases mem_insert.mp (incl (mem_of_mem_erase hg)) with rfl | mem
  · exact path
  · exact N.endpoints (mem_erase.mpr ⟨(mem_erase.mp hg).1, mem⟩)

/-- The fundamental cycle of an unsatisfied chord is minimally inconsistent.
    See `lem:fundamental`. -/
theorem fundamental_obstruction (tree : N.Forest T) (hx : T ⊆ N.satisfied x)
    (fail : d ∉ N.satisfied x) : Obstruction N.satisfied (N.fundamental T d) := by
  refine ⟨N.fundamental_bad tree hx fail, fun A small => ?_⟩
  obtain ⟨f, hf, out⟩ := not_subset.mp small.2
  have incl : A ⊆ insert d T := by
    intro g hg
    exact mem_insert.mpr ((N.on_fundamental.mp (small.1 hg)).imp_right And.left)
  rcases N.on_fundamental.mp hf with rfl | ⟨_, sep⟩
  · exact ⟨x, by grind⟩
  · exact (N.can_join ((erase_subset f T).trans hx) sep).mono (by grind)

end BalanceThresholds.Network
