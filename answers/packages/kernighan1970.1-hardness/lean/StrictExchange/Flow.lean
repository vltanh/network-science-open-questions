module

public import StrictExchange.Rigidity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem load_move (zero : R.errors y = 0) (u : Player V k) (j : Fin k) :
    bit (y (inl u) = j) =
    bit (u.1 = j) - bit (u.1 = j) * bit (R.going y u) +
      bit (u.1 = (advance k).symm j) * bit (R.going y u) := by
  rcases R.clean zero u with stay | go
  · simp [stay, going, Ne.symm (advance_ne R.many u.1), bit]
  · rw [bit_yes go, go.2, Equiv.eq_symm_apply]
    ring

/-- Net change in a block equals advances into it minus advances
    out of it. See `lem:flow`. -/
theorem load_flow (fixed : Fixed y) (zero : R.errors y = 0) (j : Fin k) :
    load y j = (16 * (size V : ℤ)) - R.tally y j + R.tally y ((advance k).symm j) := by
  have e := home_balanced (V := V) (k := k) j
  rw [load_parts, Nat.cast_mul, Nat.cast_ofNat] at e
  rw [load_parts, ← e]
  unfold Fixed at fixed
  simp only [R.load_move zero, home_left, home_right, fixed, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, bit_univ, tally]
  ring

theorem uniform (bal : Balanced y (16 * size V)) (fixed : Fixed y) (zero : R.errors y = 0)
    (i : Fin k) : R.tally y i = (#(R.selected y) : ℤ) := by
  refine cycle_all (P := fun j => R.tally y j = (#(R.selected y) : ℤ)) ?_ R.root
    (R.tally_root y) i
  intro j eq
  have flow := R.load_flow fixed zero (advance k j)
  rw [bal, Nat.cast_mul, Nat.cast_ofNat, Equiv.symm_apply_apply, eq] at flow
  omega

theorem home_of_none (fixed : Fixed y) (zero : R.errors y = 0)
    (none : ∀ i, R.tally y i = 0) : y = home := by
  funext u
  rcases u with ⟨i,v⟩|a
  · exact (R.clean zero (i,v)).resolve_right (bit_zero (none i) v)
  · exact fixed a

theorem forced_fill (all : ∀ i, R.tally y i = (h : ℤ)) {i : Fin k} (ne : i ≠ R.root)
    (v : V) : R.going y (i,v) ↔ v ∈ R.fill := by
  have sub (w : V) (go : R.going y (i,w)) : w ∈ R.fill := go.1.resolve_left ne
  refine ⟨sub v, fun hv => ?_⟩
  by_contra no
  have total : (∑ w, (bit (w ∈ R.fill) - bit (R.going y (i,w)))) = 0 := by
    rw [sum_sub_distrib, count_mem, R.full]
    exact sub_eq_zero.mpr (all i).symm
  have low := single_le_sum (f := fun w => bit (w ∈ R.fill) - bit (R.going y (i,w)))
    (fun w _ => sub_nonneg.mpr (bit_imp (sub w))) (mem_univ v)
  rw [bit_yes hv, bit_no no, total] at low
  omega

theorem forward_at_full (all : ∀ i, R.tally y i = (h : ℤ)) (i : Fin k) (v : V) :
    R.going y (i,v) ↔ v ∈ R.pick (R.selected y) i := by
  by_cases ne : i = R.root
  · subst i
    rw [pick, ite_eq_left rfl]
    exact R.goes_root y v
  · rw [pick, ite_eq_right ne]
    exact R.forced_fill all ne v

theorem forced_route (fixed : Fixed y) (zero : R.errors y = 0)
    (all : ∀ i, R.tally y i = (h : ℤ)) : y = R.route (R.selected y) := by
  funext u
  rcases u with ⟨i,v⟩|a
  · rw [route]
    split
    next e => exact ((R.forward_at_full all i v).mpr e).2
    next e => exact (R.clean zero (i,v)).resolve_right ((R.forward_at_full all i v).not.mpr e)
  · exact fixed a

end Design

end StrictExchange
end
