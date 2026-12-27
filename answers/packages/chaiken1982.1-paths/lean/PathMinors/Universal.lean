module

public import PathMinors.Network
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

theorem border_column (H : Matrix I J R) (j : Option J) : ∑ i, border H i j = 0 := by
  cases j <;> simp [border, Fintype.sum_option]

theorem border_row (H : Matrix I J R) (i : I) : ∑ j, border H (some i) j = 0 := by
  simp [border, Fintype.sum_option]

theorem exclusion (C : Matrix I J R) (i : I) (j : J)
    (a : ∀ y, ∑ x, C x y = 0) (b : ∑ y, C i y = 0) :
    (∑ y ∈ univ.erase j, ∑ x ∈ univ.erase i, C x y) = C i j := by
  simp_rw [sum_erase_eq_sub (mem_univ i), a, zero_sub]
  rw [sum_neg_distrib, sum_erase_eq_sub (mem_univ j), b, zero_sub, neg_neg]

/-- Every rectangular matrix occurs up to a factor of two. See `thm:universal`. -/
theorem universal (H : Matrix I J R) :
    (transfer (border H)).submatrix some some = (2 : R) • H := by
  ext i j
  rw [Matrix.submatrix_apply, two_gates, Matrix.smul_apply, smul_eq_mul]
  rw [exclusion _ _ _ (border_column H) (border_row H i)]
  simp [border]

theorem id_transfer (I : Type) [Fintype I] :
    transfer (1 : Matrix I I ℤ) = (2 : ℤ) •
      (1 + Matrix.replicateCol Unit (fun _ : I => (1 : ℤ)) *
        Matrix.replicateRow Unit (fun _ : I => (Fintype.card I : ℤ) - 1)) := by
  ext i j
  rw [two_gates]
  simp_rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ j)]
  simp [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, sum_sub_distrib]
  split <;> ring

/-- Unweighted networks give nonsingular minors of arbitrary order. See `cor:unweighted`. -/
theorem unweighted (I : Type) [Fintype I] :
    (transfer (1 : Matrix I I ℤ)).det =
      2 ^ Fintype.card I * (1 + Fintype.card I * ((Fintype.card I : ℤ) - 1)) := by
  rw [id_transfer, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  ring

end PathMinors
