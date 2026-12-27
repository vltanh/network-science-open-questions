module

public import BalancedExchange.Swap

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] {U W : Finset V} {L : Finset (Finset V)}

/-- A residual excess has the original sign and no greater magnitude. -/
def Between (d r : ℤ) : Prop := (0 ≤ r ∧ r ≤ d) ∨ (d ≤ r ∧ r ≤ 0)

def step (u v : V) (S : Finset V) : ℤ :=
  (if u ∈ S then 1 else 0) - (if v ∈ S then 1 else 0)

theorem erase_count (S : Finset V) {u : V} (hu : u ∈ U) :
    (↑(#(S ∩ U.erase u)) : ℤ) =
      (↑(#(S ∩ U)) : ℤ) - (if u ∈ S then 1 else 0) := by
  rw [show S ∩ U.erase u = (S ∩ U).erase u by ext; grind]
  split
  next h =>
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_erase_add_one (mem_inter.mpr ⟨h, hu⟩)
  next h => rw [erase_eq_of_notMem (by grind), sub_zero]

theorem residual (S : Finset V) {u v : V} (hu : u ∈ U) (hv : v ∈ W) :
    delta (U.erase u) (W.erase v) S = delta U W S - step u v S := by
  unfold delta step
  rw [erase_count S hu, erase_count S hv]
  omega

/-- Choose a pair in a minimal cluster meeting both sets. Each cluster
    separating the pair has a surplus on the corresponding side.
    See `lem:pairing`. -/
theorem choose_pair [Fintype V] (lam : Hierarchy L)
    (u0 : U.Nonempty) (v0 : W.Nonempty) :
    ∃ u ∈ U, ∃ v ∈ W, ∀ S ∈ L, Between (delta U W S) (step u v S) := by
  classical
  let M := (insert univ L).filter fun S => (S ∩ U).Nonempty ∧ (S ∩ W).Nonempty
  obtain ⟨T, ht, small⟩ := M.exists_min_image card
    ⟨univ, mem_filter.mpr ⟨mem_insert_self _ _, by simpa using And.intro u0 v0⟩⟩
  obtain ⟨ht, ⟨u, hu⟩, ⟨v, hv⟩⟩ := mem_filter.mp ht
  obtain ⟨ut, uU⟩ := mem_inter.mp hu
  obtain ⟨vt, vW⟩ := mem_inter.mp hv
  refine ⟨u, uU, v, vW, fun S hs => ?_⟩
  have nested : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
    rcases mem_insert.mp ht with rfl | h
    · exact Or.inl (subset_univ _)
    · exact lam S hs T h
  have hit (one : (S ∩ U).Nonempty) (two : (S ∩ W).Nonempty) :
      u ∈ S ↔ v ∈ S := by
    have le := small S (mem_filter.mpr ⟨mem_insert_of_mem hs, one, two⟩)
    rcases nested with st | ts | sj
    · rw [eq_of_subset_of_card_le st le]
      exact iff_of_true ut vt
    · exact iff_of_true (ts ut) (ts vt)
    · rw [disjoint_left] at sj
      exact iff_of_false (fun h => sj h ut) (fun h => sj h vt)
  unfold delta Between step
  by_cases su : u ∈ S <;> by_cases sv : v ∈ S
  · simp only [su,sv,ite_true]; omega
  · have a : (S ∩ U).Nonempty := ⟨u, mem_inter.mpr ⟨su, uU⟩⟩
    have b := not_nonempty_iff_eq_empty.mp (show ¬ (S ∩ W).Nonempty from
      fun h => sv ((hit a h).mp su))
    have := card_pos.mpr a
    simp only [su, sv, ite_true, ite_false, b, card_empty]
    omega
  · have b : (S ∩ W).Nonempty := ⟨v, mem_inter.mpr ⟨sv, vW⟩⟩
    have a := not_nonempty_iff_eq_empty.mp (show ¬ (S ∩ U).Nonempty from
      fun h => su ((hit h b).mpr sv))
    have := card_pos.mpr b
    simp only [su, sv, ite_true, ite_false, a, card_empty]
    omega
  · simp only [su,sv,ite_false]; omega

end BalancedExchange
