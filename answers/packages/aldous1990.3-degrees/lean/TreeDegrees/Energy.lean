module

public import TreeDegrees.Expansion
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

variable {a b : ℕ}

lemma lapHerm (G : Network a b) : (lap G).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  by_cases h : i = j
  · simp [h]
  · simp [lap, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), G.symm j i]

lemma lapPositive (G : Network a b) : (lap G).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (lapHerm G)
  intro x
  let term := fun i j => G.w i j * x i * (x i - x j)
  have ht (i : V a b) : (star x) i * ((lap G) *ᵥ x) i = ∑ j, term i j := by
    simp only [lap, sub_mulVec, Pi.sub_apply, mulVec_diagonal, Pi.star_apply, star_trivial]
    rw [show (G.w *ᵥ x) i = ∑ j, G.w i j * x j from rfl]
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold term; ring
  unfold dotProduct
  simp only [ht]
  have h : 0 ≤ ∑ i, ∑ j, (term i j + term j i) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    unfold term
    rw [G.symm j i]
    linarith [mul_nonneg (G.nonneg i j) (sq_nonneg (x i - x j))]
  simp only [sum_add_distrib] at h
  have hc : (∑ i, ∑ j, term j i) = ∑ i, ∑ j, term i j := sum_comm
  rw [hc] at h
  linarith

lemma groundPositive (G : Network a b) (ht : 0 < (trees G).eval 1) :
    (grounded G 1).PosDef := by
  have h : (grounded G 1).PosSemidef := by
    apply (lapPositive G).add
    apply PosSemidef.diagonal
    intro i
    cases i <;> simp [mark]
  rw [h.posDef_iff_isUnit, isUnit_iff_isUnit_det, ← matrixTree]
  exact isUnit_iff_ne_zero.mpr ht.ne'

lemma interiorPositive (G : Network a b) (ht : 0 < (trees G).eval 1) :
    (lap G).toBlocks₂₂.PosDef := by
  have h := (groundPositive G ht).submatrix
    (show Function.Injective (Sum.inr : Fin b → V a b) from Sum.inr_injective)
  have he : (grounded G 1).submatrix Sum.inr Sum.inr = (lap G).toBlocks₂₂ := by
    ext i j
    simp [grounded, toBlocks₂₂, mark, diagonal_apply]
  exact he ▸ h

end TreeDegrees
