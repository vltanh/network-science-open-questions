module

public import TreeDegrees.Energy

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

variable {a b : ℕ}

def boundary (G : Network a b) : Matrix (Neighbors a) (Neighbors a) ℝ :=
  (lap G).toBlocks₁₁ - (lap G).toBlocks₁₂ * (lap G).toBlocks₂₂⁻¹ * (lap G).toBlocks₁₂ᴴ

private lemma offDiag (G : Network a b) : (lap G).toBlocks₁₂ᴴ = (lap G).toBlocks₂₁ := by
  ext i j
  exact congrArg (fun A : Matrix (V a b) (V a b) ℝ => A (Sum.inr i) (Sum.inl j))
    (lapHerm G)

lemma boundaryPSD (G : Network a b) (ht : 0 < (trees G).eval 1) :
    (boundary G).PosSemidef := by
  have hp := interiorPositive G ht
  let inst := hp.isUnit.invertible
  apply (PosDef.fromBlocks₂₂ _ _ hp).mp
  rw [offDiag, fromBlocks_toBlocks]
  exact lapPositive G

lemma traceBound (G : Network a b) (ht : 0 < (trees G).eval 1) :
    (boundary G).trace ≤ budget G := by
  have h := (interiorPositive G ht).posSemidef.inv.mul_mul_conjTranspose_same
    (lap G).toBlocks₁₂
  have ha : (lap G).toBlocks₁₁.trace = budget G := by
    unfold trace
    exact sum_congr rfl fun i _ => by
      simp only [diag_apply, toBlocks₁₁, of_apply, lap, Matrix.sub_apply,
        diagonal_apply_eq, G.loopless, sub_zero]
  unfold boundary
  rw [trace_sub, ha]
  exact sub_le_self _ h.trace_nonneg

lemma detReduction (G : Network a b) (ht : 0 < (trees G).eval 1) (x : ℝ) :
    (grounded G x).det = (lap G).toBlocks₂₂.det *
      (scalar (Neighbors a) x + boundary G).det := by
  let inst := (interiorPositive G ht).isUnit.invertible
  have he : grounded G x = fromBlocks (scalar (Neighbors a) x + (lap G).toBlocks₁₁)
      (lap G).toBlocks₁₂ (lap G).toBlocks₁₂ᴴ (lap G).toBlocks₂₂ := by
    rw [offDiag]
    ext i j
    cases i <;> cases j <;>
      simp [grounded, fromBlocks, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
        scalar_apply, mark, diagonal_apply, add_comm]
  rw [he, det_fromBlocks₂₂, invOf_eq_nonsing_inv, add_sub_assoc]
  rfl

end TreeDegrees
