module

public import PrefixTransport.Corner

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

theorem feasible_supplies {P : Problem} {x : Table} (hx : Feasible P x) : Supplies P := by
  constructor
  · intro i hi
    rw [← hx.2.1.1 i hi]
    exact sum_nonneg fun j hj => hx.1 i hi j (mem_range.mp hj)
  · intro j hj
    rw [← hx.2.1.2 j hj]
    exact sum_nonneg fun i hi => hx.1 i (mem_range.mp hi) j hj

theorem feasible_balanced {P : Problem} {x : Table} (hx : Feasible P x) : Balanced P :=
  (total_balance P x hx.2.1).symm.trans (total_balance_col P x hx.2.1)

theorem feasible_upper {P : Problem} {x : Table} (hx : Feasible P x) : Upper P x := by
  refine ⟨?_, ?_, hx.2.2⟩
  · intro i hi j hj
    rw [← hx.2.1.1 i hi]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj)
      fun s hs _ => hx.1 i hi s (mem_range.mp hs)
  · intro i hi j hj
    rw [← hx.2.1.2 j hj]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi)
      fun r hr _ => hx.1 r (mem_range.mp hr) j hj

private theorem row_ub {P : Problem} {x : Table} (hu : Upper P x) (ha : Supplies P)
    (i : ℕ) (hi : i ∈ range P.m) : row x i P.n ≤ P.a i := by
  have him := mem_range.mp hi
  cases he : P.n with
  | zero => simpa [row] using ha.1 i him
  | succ j => exact hu.1 i him j (by omega)

private theorem col_ub {P : Problem} {x : Table} (hu : Upper P x) (ha : Supplies P)
    (j : ℕ) (hj : j ∈ range P.n) : col x P.m j ≤ P.b j := by
  have hjn := mem_range.mp hj
  cases he : P.m with
  | zero => simpa [col] using ha.2 j hjn
  | succ i => exact hu.2.1 i (by omega) j hjn

/-- The bottom-right total detects feasibility for balanced margins. See `thm:feasible`. -/
theorem feasibility (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) (hb : Balanced P) :
    ((∃ y, Feasible P y) ↔ Feasible P x) ∧
    (Feasible P x ↔ total x P.m P.n = ∑ i ∈ range P.m, P.a i) := by
  obtain ⟨hu, hd⟩ := greatest P x hx
  have ht := row_ub hu ha
  have he := col_ub hu ha
  have eq : Feasible P x ↔ total x P.m P.n = ∑ i ∈ range P.m, P.a i := by
    refine ⟨fun h => total_balance P x h.2.1, fun h => ?_⟩
    refine ⟨nonnegative P x hx ha hc, ⟨?_, ?_⟩, hu.2.2⟩
    · intro i hi
      exact (sum_eq_sum_iff_of_le ht).mp h i (mem_range.mpr hi)
    · intro j hj
      rw [total_by_cols] at h
      exact (sum_eq_sum_iff_of_le he).mp (h.trans hb) j (mem_range.mpr hj)
  refine ⟨⟨?_, fun h => ⟨x, h⟩⟩, eq⟩
  rintro ⟨y, hy⟩
  apply eq.mpr
  refine le_antisymm (sum_le_sum ht) ?_
  rw [← total_balance P y hy.2.1]
  exact hd y (feasible_upper hy) _ le_rfl _ le_rfl

end PrefixTransport
