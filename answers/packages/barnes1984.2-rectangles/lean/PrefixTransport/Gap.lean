module

public import PrefixTransport.Margins

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

private theorem parts (n : ℕ) (c x y : ℕ → ℝ)
    (h : (∑ i ∈ range n, x i) = ∑ i ∈ range n, y i) :
    (∑ i ∈ range n, c i * x i) - (∑ i ∈ range n, c i * y i) =
    ∑ i ∈ range n, (c i - c (i + 1)) *
      ((∑ r ∈ range (i + 1), x r) - ∑ r ∈ range (i + 1), y r) := by
  let T (i : ℕ) := c i * ((∑ r ∈ range i, x r) - ∑ r ∈ range i, y r)
  have ht : T n - T 0 = 0 := by simp [T, h]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← ht, ← sum_range_sub T]
  apply sum_congr rfl
  intro i _
  dsimp only [T]
  rw [sum_range_succ, sum_range_succ]
  ring

theorem margin_left {P : Problem} {x y : Table} (hx : Margins P x) (hy : Margins P y)
    {i : ℕ} (hi : i ≤ P.m) : total x i P.n = total y i P.n := by
  apply sum_congr rfl
  intro r hr
  have hr' := (mem_range.mp hr).trans_le hi
  exact (hx.1 r hr').trans (hy.1 r hr').symm

theorem margin_top {P : Problem} {x y : Table} (hx : Margins P x) (hy : Margins P y)
    {j : ℕ} (hj : j ≤ P.n) : total x P.m j = total y P.m j := by
  rw [total_by_cols, total_by_cols]
  apply sum_congr rfl
  intro s hs
  have hs' := (mem_range.mp hs).trans_le hj
  exact (hx.2 s hs').trans (hy.2 s hs').symm

/-- Summation by parts expresses the objective difference through prefix totals. See `lem:gap`. -/
theorem gap (P : Problem) (x y c : Table) (hx : Margins P x) (hy : Margins P y) :
    value P c x - value P c y =
      ∑ i ∈ range P.m, ∑ j ∈ range P.n,
        (c i j + c (i + 1) (j + 1) - c i (j + 1) - c (i + 1) j) *
        (total x (i + 1) (j + 1) - total y (i + 1) (j + 1)) := by
  unfold value
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range P.m, ∑ j ∈ range P.n,
        (c i j - c i (j + 1)) * (row x i (j + 1) - row y i (j + 1)) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      exact parts P.n (c i) (x i) (y i) ((hx.1 i h).trans (hy.1 i h).symm)
    _ = _ := by
      rw [sum_comm, sum_comm (s := range P.m)]
      apply sum_congr rfl
      intro j hj
      have h := parts P.m (fun i => c i j - c i (j + 1))
        (fun i => row x i (j + 1)) (fun i => row y i (j + 1))
        (margin_top hx hy (mem_range.mp hj))
      rw [← sum_sub_distrib] at h
      simp only [← mul_sub] at h
      rw [h]
      apply sum_congr rfl
      intro i _
      congr 1
      ring

end PrefixTransport
