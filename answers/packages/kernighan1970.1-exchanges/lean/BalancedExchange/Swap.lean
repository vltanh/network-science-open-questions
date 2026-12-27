module

public import BalancedExchange.Cost

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p : V → B} {i j : B} {u v : V} {n : ℕ}

/-- The signed excess of U over W in S. -/
def delta (U W S : Finset V) : ℤ :=
  (↑(#(S ∩ U)) : ℤ) - ↑(#(S ∩ W))

omit [DecidableEq B] [Fintype V] in
theorem exchange_comm (p : V → B) (u v : V) : exchange p u v = exchange p v u := by
  funext t
  unfold exchange
  split_ifs <;> grind

theorem source_block (hu : p u = i) (hv : p v = j) (ne : i ≠ j) :
    block (exchange p u v) i = insert v ((block p i).erase u) := by
  ext t
  simp only [in_block, mem_insert, mem_erase, exchange]
  split_ifs <;> grind

theorem other_block {b : B} (hu : p u = i) (hv : p v = j) (bi : b ≠ i) (bj : b ≠ j) :
    block (exchange p u v) b = block p b := by
  ext t
  simp only [in_block, exchange]
  split_ifs <;> grind

theorem balanced_exchange (hp : Balanced p n) (u v : V) :
    Balanced (exchange p u v) n := by
  intro i
  by_cases eq : p u = p v
  · have same : exchange p u v = p := by funext t; unfold exchange; split_ifs <;> grind
    rw [same]
    exact hp i
  have aux {x y : V} (h : p x ≠ p y) : #(block (exchange p x y) (p x)) = n := by
    rw [source_block rfl rfl h, card_insert_of_notMem (by simp [in_block, Ne.symm h])]
    have h' := card_erase_add_one (in_block.mpr (show p x = p x from rfl))
    exact h'.trans (hp _)
  by_cases hi : i = p u
  · exact hi.symm ▸ aux eq
  by_cases hj : i = p v
  · rw [exchange_comm, hj]
    exact aux (Ne.symm eq)
  rw [other_block rfl rfl hi hj]
  exact hp _

theorem card_change (S : Finset V) (hu : p u = i) (hv : p v = j) (ne : i ≠ j) :
    (↑(#(S ∩ block (exchange p u v) i)) : ℝ) =
      ↑(#(S ∩ block p i)) - (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
  rw [source_block hu hv ne]
  have ui := in_block.mpr hu
  have vi : v ∉ block p i := by simp [in_block, hv, ne.symm]
  have erase : S ∩ (block p i).erase u = (S ∩ block p i).erase u := by ext; grind
  have first : (↑(#(S ∩ (block p i).erase u)) : ℝ) =
      ↑(#(S ∩ block p i)) - (if u ∈ S then 1 else 0) := by
    rw [erase]
    split
    next h =>
      rw [eq_sub_iff_add_eq]
      exact_mod_cast card_erase_add_one (mem_inter.mpr ⟨h, ui⟩)
    next h => rw [erase_eq_of_notMem (by grind), sub_zero]
  rw [← first]
  by_cases h : v ∈ S
  · rw [show S ∩ insert v ((block p i).erase u) = insert v (S ∩ (block p i).erase u) by
          ext; grind, card_insert_of_notMem (by grind)]
    simp [h]
  · rw [show S ∩ insert v ((block p i).erase u) = S ∩ (block p i).erase u by ext; grind]
    simp [h]

variable [Fintype B]

/-- The change in a cluster depends only on the two affected counts.
    See `lem:swap`. -/
theorem swap_formula (S : Finset V) (hu : p u = i) (hv : p v = j) (ne : i ≠ j) :
    let t : ℝ := (if u ∈ S then 1 else 0) - (if v ∈ S then 1 else 0)
    square p S - square (exchange p u v) S =
      2 * t * ((delta (block p i) (block p j) S : ℝ) - t) := by
  dsimp only
  unfold square
  rw [← sum_sub_distrib]
  have mem : ({i,j} : Finset B) ⊆ univ := subset_univ _
  rw [← sum_subset mem (by
    intro b _ out
    rw [other_block hu hv (by grind) (by grind), sub_self])]
  rw [sum_pair ne, card_change S hu hv ne, exchange_comm, card_change S hv hu ne.symm]
  simp only [delta, Int.cast_sub, Int.cast_natCast]
  ring

end BalancedExchange
