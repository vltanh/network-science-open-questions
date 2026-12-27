module

public import StrictExchange.Surface
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B : Type} [Fintype X] [Fintype B] {n q : ℕ} {M : X → B → ℤ}

/-- A table of label frequencies in equal groups. -/
structure Margins (M : X → B → ℤ) (n q : ℕ) : Prop where
  nn : ∀ u i, 0 ≤ M u i
  row : ∀ u, ∑ i, M u i = (q : ℤ)
  col : ∀ i, ∑ u, M u i = (n : ℤ) * q

def slots (M : X → B → ℤ) (n : ℕ) (u : X) : Finset (B × Fin n) :=
  univ.filter fun p => 0 < M u p.1

theorem slot_hall (a : Margins M n q) (pos : 0 < q) (S : Finset X) :
    #S ≤ #(S.biUnion (slots M n)) := by
  let T := univ.filter fun i => ∃ u ∈ S, 0 < M u i
  have eq : S.biUnion (slots M n) = T ×ˢ univ := by
    ext p
    simp [T, slots]
  rw [eq, card_product, card_univ, Fintype.card_fin]
  have supply (u : X) (hu : u ∈ S) : ∑ i ∈ T, M u i = (q : ℤ) := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) (a.row u)
    intro i _ hi
    have no : ¬ 0 < M u i := fun h => hi (mem_filter.mpr ⟨mem_univ _,u,hu,h⟩)
    exact le_antisymm (le_of_not_gt no) (a.nn ..)
  have demand (i : B) (_ : i ∈ T) : ∑ u ∈ S, M u i ≤ (n : ℤ) * q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => a.nn u i)).trans_eq (a.col i)
  have cap := sum_le_sum demand
  rw [sum_comm, sum_congr rfl supply] at cap
  simp only [sum_const, nsmul_eq_mul, ← mul_assoc] at cap
  exact_mod_cast Int.le_of_mul_le_mul_right cap (by omega)

theorem table_size (a : Margins M n q) (pos : 0 < q) :
    Fintype.card X = Fintype.card (B × Fin n) := by
  have e : (∑ _ : X, (q : ℤ)) = ∑ _ : B, (n : ℤ) * q := by
    calc
      _ = ∑ u, ∑ i, M u i := sum_congr rfl fun u _ => (a.row u).symm
      _ = _ := by rw [sum_comm]; simp only [a.col]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at e
  rw [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast mul_right_cancel₀ (show (q : ℤ) ≠ 0 by omega) e

/-- Hall's theorem assigns every row a positive slot, giving the
    required label quotas. See `lem:round-one`. -/
theorem one_round (a : Margins M n q) (pos : 0 < q) :
    ∃ z : X → B, Balanced z n ∧ ∀ u, 0 < M u (z u) := by
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' (slots M n)).mp
    (slot_hall a pos)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, table_size a pos⟩)
  refine ⟨fun u => (e u).1, fun i => ?_, fun u => (mem_filter.mp (ok u)).2⟩
  have eq := e.sum_comp (fun p => bit (p.1 = i))
  refine eq.trans ?_
  rw [Fintype.sum_prod_type]
  simp [← mul_sum]

end StrictExchange
end
