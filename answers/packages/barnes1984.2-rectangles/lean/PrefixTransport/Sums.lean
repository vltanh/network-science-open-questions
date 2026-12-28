module

public import PrefixTransport.Defs

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

@[simp] theorem left_total (x : Table) (j : ℕ) : total x 0 j = 0 := by
  simp [total]

@[simp] theorem bottom_total (x : Table) (i : ℕ) : total x i 0 = 0 := by
  simp [total, row]

theorem total_row (x : Table) (i j : ℕ) :
    total x (i + 1) j = total x i j + row x i j := by
  exact sum_range_succ (fun r => row x r j) i

theorem total_col (x : Table) (i j : ℕ) :
    total x i (j + 1) = total x i j + col x i j := by
  simp only [total, row, col, sum_range_succ, sum_add_distrib]

theorem total_slab (x : Table) (g i j : ℕ) (h : g ≤ i) :
    slab x g i j = total x i j - total x g j :=
  sum_Ico_eq_sub (fun r => row x r j) h

theorem row_succ (x : Table) (i j : ℕ) : row x i (j + 1) = row x i j + x i j :=
  sum_range_succ (x i) j

theorem col_succ (x : Table) (i j : ℕ) : col x (i + 1) j = col x i j + x i j :=
  sum_range_succ (fun r => x r j) i

theorem total_by_cols (x : Table) (i j : ℕ) :
    total x i j = ∑ s ∈ range j, col x i s := by
  unfold total row col
  rw [sum_comm]

theorem total_cell (x : Table) (i j : ℕ) :
    total x (i + 1) (j + 1) = total x i (j + 1) + total x (i + 1) j - total x i j + x i j := by
  rw [total_row, total_row x i j, row_succ]
  ring

theorem mixed_total (F : Table) (hl : ∀ j, F 0 j = 0) (hb : ∀ i, F i 0 = 0) :
    total (fun i j => (F (i + 1) (j + 1) - F (i + 1) j) - (F i (j + 1) - F i j)) = F := by
  funext i j
  unfold total row
  simp only [sum_sub_distrib (fun _ => _ - _) (fun _ => _ - _), sum_range_sub, hb, sub_zero]
  rw [sum_range_sub (fun i => F i j), hl, sub_zero]

theorem total_balance (P : Problem) (x : Table) (hx : Margins P x) :
    total x P.m P.n = ∑ i ∈ range P.m, P.a i := by
  exact sum_congr rfl (fun i hi => hx.1 i (mem_range.mp hi))

theorem total_balance_col (P : Problem) (x : Table) (hx : Margins P x) :
    total x P.m P.n = ∑ j ∈ range P.n, P.b j := by
  rw [total_by_cols]
  exact sum_congr rfl (fun j hj => hx.2 j (mem_range.mp hj))

end PrefixTransport
