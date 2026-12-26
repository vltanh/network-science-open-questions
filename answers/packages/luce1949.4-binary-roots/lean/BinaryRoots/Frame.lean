module

public import BinaryRoots.Linear

public section

open Matrix

namespace BinaryRoots

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {X Y B D : Matrix V V ℝ} {U : Matrix V I ℝ}

private lemma project_difference (hd : Constraints B D) (hU : Frame B U) :
    U * Uᵀ * D = D := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact hU.2.2 _ (constraints_range hd v)

/-- The residual compression retains the whole difference. -/
theorem recover_difference (hd : Constraints B D) (hU : Frame B U) :
    U * (Uᵀ * D * U) * Uᵀ = D := by
  have hp := project_difference hd hU
  have hq := congrArg Matrix.transpose hp
  rw [transpose_mul, transpose_mul, transpose_transpose, hd.1] at hq
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hp, Matrix.mul_assoc, hq]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
private lemma compressed_symmetric (hs : Dᵀ = D) :
    (Uᵀ * D * U)ᵀ = Uᵀ * D * U := by
  rw [transpose_mul, transpose_mul, hs, transpose_transpose, Matrix.mul_assoc]

/-- Independent diagonal tests can eliminate off-diagonal ambiguity. -/
theorem diagonal_test (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (ht : ∀ H : Matrix I I ℝ, Hᵀ = H → (∀ i, (U * H * Uᵀ) i i = 0) → H = 0) :
    X = Y := by
  have hd := root_constraints hX hY hx hy hg hf
  have he := recover_difference hd hU
  have hz := ht _ (compressed_symmetric hd.1) (by rw [he]; exact hd.2.1)
  rw [hz, Matrix.mul_zero, Matrix.zero_mul] at he
  exact sub_eq_zero.mp he.symm

lemma trace_compression (hd : Constraints B D) (hU : Frame B U) :
    (Uᵀ * D * U).trace = 0 := by
  have h := congrArg Matrix.trace (project_difference hd hU)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm] at h
  exact h.trans (by simp [Matrix.trace, hd.2.1])

lemma compressed_equal (hd : Constraints B (X - Y)) (hU : Frame B U)
    (he : Uᵀ * X * U = Uᵀ * Y * U) : X = Y := by
  have h := recover_difference hd hU
  rw [Matrix.mul_sub, Matrix.sub_mul, he, sub_self, Matrix.mul_zero, Matrix.zero_mul] at h
  exact sub_eq_zero.mp h.symm

/-- A residual line carries no ambiguity because every difference has trace zero. -/
theorem residual_line (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) {u : Matrix V (Fin 1) ℝ} (hu : Frame B u) :
    X = Y := by
  have hd := root_constraints hX hY hx hy hg hf
  have h := trace_compression hd hu
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at h
  apply compressed_equal hd hu
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.trace] using h

private lemma intertwine (hX : Binary X) (hs : Xᵀ = X) (hx : X * X = B)
    (hU : Frame B U) : X * U = U * (Uᵀ * X * U) := by
  rw [Matrix.mul_assoc Uᵀ]
  apply Matrix.ext_col
  intro j
  exact (hU.2.2 _ (preserves_residual hX hs hx (hU.2.1 j))).symm

lemma compression_square (hX : Binary X) (hs : Xᵀ = X) (hx : X * X = B)
    (hU : Frame B U) :
    (Uᵀ * X * U) * (Uᵀ * X * U) = Uᵀ * B * U := by
  rw [Matrix.mul_assoc _ U, ← intertwine hX hs hx hU, Matrix.mul_assoc Uᵀ,
    ← Matrix.mul_assoc X, hx, Matrix.mul_assoc]

end BinaryRoots
