module

public import BalancedExchange.Grouping

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q : V → Option B} {T : Finset V} {L : Finset (Finset V)} {n : ℕ}

/-- Replacing the entire blank set takes at most n+1 changes per
    outgoing blank, with all colors remaining full. See `lem:pool-trades`. -/
theorem replace_blanks (lam : Hierarchy L) (hp : Uniform p n)
    (old : ∀ S ∈ L, Equitable p S) (sz : #(block p none) = #T) :
    ∃ q, Uniform q n ∧ block q none = T ∧ (∀ S ∈ L, Equitable q S) ∧
      edits p q ≤ #(block p none \ T) * (n+1) := by
  generalize he : #(block p none \ T) = d
  induction d generalizing p with
  | zero =>
    have le : block p none ⊆ T := by
      intro x hx
      by_contra bad
      have := card_pos.mpr (show (block p none \ T).Nonempty from ⟨x, mem_sdiff.mpr ⟨hx, bad⟩⟩)
      omega
    exact ⟨p, hp, eq_of_subset_of_card_le le sz.ge, old, by simp [edits]⟩
  | succ d ih =>
    have other : #(T \ block p none) = d + 1 := by
      have x := card_sdiff_add_card_inter T (block p none)
      rw [inter_comm] at x
      have y := card_sdiff_add_card_inter (block p none) T
      omega
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < #(block p none \ T) by omega)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #(T \ block p none) by omega)
    obtain ⟨up, uT⟩ := mem_sdiff.mp hu
    obtain ⟨vT, vp⟩ := mem_sdiff.mp hv
    obtain ⟨q, hq, tr, good, cost⟩ :=
      realize_uniform lam hp old (in_block.mp up) (fun e => vp (in_block.mpr e))
    have sz' : #(block q none) = #T := by
      rw [tr, card_insert_of_notMem (by grind), card_erase_add_one up, sz]
    have he' : #(block q none \ T) = d := by
      rw [show block q none \ T = (block p none \ T).erase u by rw [tr]; ext; grind,
        card_erase_of_mem hu, he]
      omega
    obtain ⟨r, hr, target, done, tail⟩ := ih hq good sz' he'
    refine ⟨r, hr, target, done, (edits_triangle p q r).trans ?_⟩
    rw [Nat.succ_mul]
    omega

end BalancedExchange
