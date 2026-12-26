module

public import Checkerboards.Construction
import Mathlib.Data.Finset.Max

public section

namespace Checkerboards
open Finset
variable {m n : ℕ}

private theorem project (M : Board m n) (i : Fin m) :
    ∃ r c, edits M r c = ∑ j,
      min (differences (allCells m n) M i j) (n-differences (allCells m n) M i j) := by
  let d := differences (allCells m n) M
  let r := fun j ↦ decide (n-d i j < d i j)
  refine ⟨r,M i,?_⟩
  unfold edits
  refine sum_congr rfl fun j _ ↦ ?_
  have h : d i j = (univ.filter fun k ↦ M i k ≠ M j k).card := by
    unfold d
    rw [diff_card,common_all]
  have t := card_filter_add_card_filter_not (s:=univ) (fun k ↦ M i k ≠ M j k)
  rw [card_fin,←h] at t
  change _ = min (d i j) (n-d i j)
  by_cases flip : n-d i j < d i j
  · rw [min_eq_right flip.le]
    have eq : (univ.filter fun k ↦ M j k ≠ (r j ^^ M i k)) =
        (univ.filter fun k ↦ ¬M i k ≠ M j k) := by
      apply filter_congr
      intro k _
      have eq : r j = true := decide_eq_true flip
      rw [eq]
      cases M i k <;> cases M j k <;> decide
    rw [eq]
    omega
  rw [min_eq_left (by omega),h]
  congr 1
  apply filter_congr
  intro k _
  have eq : r j = false := decide_eq_false flip
  rw [eq]
  cases M i k <;> cases M j k <;> decide

theorem stability (M : Board m n) (hm : 0 < m) (hn : 2 ≤ n) :
    ∃ r c, m*(n-1)*edits M r c ≤
      16*(halfProduct m * halfProduct n - count (allCells m n) M) := by
  let d := differences (allCells m n) M
  let row := fun i ↦ ∑ j, min (d i j) (n-d i j)
  obtain ⟨i,_,least⟩ := exists_min_image univ row ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨r,c,e⟩ := project M i
  change edits M r c = row i at e
  have mn : m*row i ≤ ∑ j, row j := by
    have b := sum_le_sum (s:=univ) (fun j hj ↦ least j hj)
    simpa using b
  have each : ∀ i j, n*min (d i j) (n-d i j) ≤ 2*(d i j * (n-d i j)) := by
    intro i j
    exact minority ((diff_le (allCells m n) M i j).trans (by simp))
  have sum : n*(∑ j, row j) ≤ 4*defect (allCells m n) M n := by
    have t := twice (fun i j ↦ d i j * (n-d i j)) (by simp [d])
      (by intro u v; unfold d; rw [diff_symm _ _ u v])
    change 2*defect (allCells m n) M n = _ at t
    rw [show 4 = 2*2 by rfl,mul_assoc,t]
    unfold row
    simp only [mul_sum]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ each i j
  have s := (Nat.mul_le_mul_left n mn).trans sum
  have b := all_bound M
  have t := rectangle M
  refine ⟨r,c,?_⟩
  rw [e]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  nlinarith only [Nat.mul_le_mul_left (n-1) s,b,
    congrArg (n*16*·) (Nat.sub_add_cancel t)]

end Checkerboards
