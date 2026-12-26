module

public import Checkerboards.Structure
import Mathlib.Order.Interval.Finset.Fin

public section

namespace Checkerboards
open Finset
variable {m n : ℕ}

theorem off_common (i j : Fin n) :
    common (offDiag n) i j = (univ.erase i).erase j := by
  ext c
  simp [offDiag,ne_comm,and_comm]

theorem off_size (i j : Fin n) (ne : i ≠ j) :
    (common (offDiag n) i j).card = n-2 := by
  rw [off_common,card_erase_of_mem (by simp [ne.symm]),card_erase_of_mem (mem_univ _),card_fin]
  omega

theorem off_column (c : Fin n) :
    (univ.filter fun i ↦ offDiag n i c = true).card = n-1 := by
  have eq : (univ.filter fun i ↦ offDiag n i c = true) = univ.erase c := by
    ext i
    simp [offDiag]
  rw [eq,card_erase_of_mem (mem_univ _),card_fin]

private def part (i : Fin n) := decide (i.val < n / 2)

private theorem side (n : ℕ) :
    (univ.filter fun i : Fin n ↦ part i = true).card = n/2 ∧
    (univ.filter fun i : Fin n ↦ part i = false).card = n-n/2 := by
  by_cases z : n = 0
  · subst n
    simp
  let k : Fin n := ⟨n/2,by omega⟩
  have l : (univ.filter fun i : Fin n ↦ part i = true) = Iio k := by
    ext i
    simp [part,k,Fin.lt_def]
  have r : (univ.filter fun i : Fin n ↦ part i = false) = Ici k := by
    ext i
    simp [part,k,Fin.le_def]
  rw [l,r,Fin.card_Iio,Fin.card_Ici]
  exact ⟨rfl,rfl⟩

private theorem align (G : Board m n) : Colorable G (blocks m n) part := by
  intro i j c _
  change ((part i ^^ part c) = (part j ^^ part c)) ↔ part i = part j
  cases part i <;> cases part j <;> cases part c <;> decide

private theorem forward_blocks (G : Board m n) (i j : Fin m) (dis : part i ≠ part j) :
    forward G (blocks m n) i j =
      ((common G i j).filter fun c ↦ part c = part j).card := by
  unfold forward
  congr 1
  apply filter_congr
  intro c _
  change ((part i ^^ part c) = true ∧ (part j ^^ part c) = false) ↔ part c = part j
  revert dis
  cases part i <;> cases part j <;> cases part c <;> decide

theorem rectangle_attained (m n : ℕ) :
    count (allCells m n) (blocks m n) = halfProduct m * halfProduct n := by
  apply split_count
  refine ⟨part,?_,fun i j ↦ ⟨align _ i j,fun ne ↦ ?_⟩⟩
  · rw [(side m).1,(side m).2]; rfl
  rw [weight,forward_blocks _ i j ne,forward_blocks _ j i ne.symm,common_all,common_all]
  revert ne
  cases part i <;> cases part j <;> simp [halfProduct,(side n).1,(side n).2,mul_comm]

private theorem erase_sides (i j : Fin n) (ne : part i ≠ part j) :
    forward (offDiag n) (blocks n n) i j =
      (univ.filter fun c : Fin n ↦ part c = part j).card - 1 := by
  rw [forward_blocks _ i j ne,off_common,filter_erase,filter_erase,
    erase_eq_of_notMem (a:=i) (by simp [ne]),card_erase_of_mem (by simp)]

theorem loopless_attained (n : ℕ) (hn : 4 ≤ n) :
    count (offDiag n) (blocks n n) = halfProduct n * halfProduct (n-2) := by
  apply split_count
  refine ⟨part,?_,fun i j ↦ ⟨align _ i j,fun ne ↦ ?_⟩⟩
  · rw [(side n).1,(side n).2]; rfl
  rw [weight,erase_sides i j ne,erase_sides j i ne.symm]
  have h : halfProduct (n-2) = (n/2-1)*(n-n/2-1) := by
    unfold halfProduct
    congr 1 <;> omega
  revert ne
  cases part i <;> cases part j <;> simp [h,(side n).1,(side n).2,mul_comm]

end Checkerboards
