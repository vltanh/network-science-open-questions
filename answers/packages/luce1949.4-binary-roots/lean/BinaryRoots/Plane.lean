module

public import BinaryRoots.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Matrix

namespace BinaryRoots

private lemma two_by_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * A = A.trace • A + (((A * A).trace - A.trace ^ 2) / 2) • (1 : Matrix _ _ ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

private lemma compressions_equal {A C T : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : A * A = T) (hc : C * C = T) (ht : A.trace = C.trace)
    (hz : A.trace ≠ 0) : A = C := by
  have hu := two_by_two A
  have hv := two_by_two C
  rw [ha] at hu
  rw [hc, ← ht] at hv
  have he := add_right_cancel (hu.symm.trans hv)
  ext i j
  exact mul_left_cancel₀ hz (congrArg (fun M => M i j) he)

variable {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} {U : Matrix V (Fin 2) ℝ}

omit [DecidableEq V] in
private lemma candidate_square (hX : Binary X) (hY : Binary Y) (hs : Xᵀ = X)
    (ht : Yᵀ = Y) (hx : X * X = B) (hd : Constraints B (X - Y)) :
    Constraints B (X * X - Y * Y) := by
  obtain ⟨_, _, hc, ho, hg, hk⟩ := hd
  rw [Matrix.sub_mulVec, sub_eq_zero] at ho hg
  have he := degree_of_symmetric hX hs hx
  have hf := degree_of_symmetric hY ht rfl
  have hYc : Commute Y B := by
    have h := (commutes_square hx).sub_left hc
    rwa [sub_sub_cancel] at h
  have hw : (X * X) *ᵥ 1 = (Y * Y) *ᵥ 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← ho, he, hg]
  have hcc := ((commutes_square hx).mul_left (commutes_square hx)).sub_left
    (hYc.mul_left hYc)
  refine ⟨by rw [transpose_sub, transpose_mul, transpose_mul, hs, ht], ?_, hcc,
    by rw [Matrix.sub_mulVec, hw, sub_self], ?_, ?_⟩
  · intro i
    rw [Matrix.sub_apply, sub_eq_zero, hx]
    exact congrFun (he.symm.trans (ho.trans hf)) i
  · have hd : X *ᵥ B.diag = B *ᵥ 1 := by rw [← he, mulVec_mulVec, hx]
    rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hg, hd, mulVec_mulVec,
      mulVec_mulVec, (commutes_square hx).eq, hYc.eq, ← mulVec_mulVec, ← mulVec_mulVec,
      ho, sub_self]
  · intro v hv
    have heq := hk v hv
    rw [Matrix.sub_mulVec, sub_eq_zero] at heq
    rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← heq,
      symmetric_kills_kernel hs hx hv, mulVec_zero, mulVec_zero, sub_self]

private lemma candidate_compression (hX : Binary X) (hs : Xᵀ = X)
    (hx : X * X = B) (hd : Constraints B (X - Y)) (hU : Frame B U) :
    (Uᵀ * Y * U) * (Uᵀ * Y * U) = Uᵀ * (Y * Y) * U := by
  have hp : U * Uᵀ * (X - Y) = X - Y := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hU.2.2 _ (constraints_range hd v)
  have hu : U * Uᵀ * X * U = X * U := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    apply Matrix.ext_col
    intro j
    exact hU.2.2 _ (preserves_residual hX hs hx (hU.2.1 j))
  have hv := congrArg (fun A => A * U) hp
  rw [Matrix.mul_sub, Matrix.sub_mul, hu, Matrix.sub_mul] at hv
  have hy := sub_right_inj.mp hv
  rw [Matrix.mul_assoc, Matrix.mul_assoc U] at hy
  rw [Matrix.mul_assoc _ U, Matrix.mul_assoc Uᵀ Y U, hy, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- On a residual plane, the trace decides whether the linear system alone is exact. -/
theorem plane_test (hX : Binary X) (hY : Binary Y) (hs : Xᵀ = X)
    (ht : Yᵀ = Y) (hx : X * X = B) (hd : Constraints B (X - Y)) (hU : Frame B U) :
    Y * Y = B ↔ Y = X ∨ (Uᵀ * X * U).trace = 0 := by
  have htr := trace_compression hd hU
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at htr
  have ha := compression_square hX hs hx hU
  constructor
  · intro hy
    by_cases hz : (Uᵀ * X * U).trace = 0
    · exact .inr hz
    exact .inl (compressed_equal hd hU (compressions_equal ha
      (compression_square hY ht hy hU) htr hz)).symm
  · rintro (rfl|hz)
    · exact hx
    have hc := candidate_square hX hY hs ht hx hd
    have htc := trace_compression hc hU
    have hb := candidate_compression hX hs hx hd hU
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero, hx] at htc
    have hu := two_by_two (Uᵀ * X * U)
    have hv := two_by_two (Uᵀ * Y * U)
    rw [ha, hz, htc, zero_smul, zero_add] at hu
    rw [hb, ← htr, hz, zero_smul, zero_add] at hv
    exact ((compressed_equal hc hU (by rw [hx]; exact hu.trans hv.symm)).symm.trans hx)

/-- A nonscalar square on a residual plane determines the entire root. -/
theorem residual_plane (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (hT : ∀ r : ℝ, Uᵀ * B * U ≠ r • (1 : Matrix _ _ ℝ)) : X = Y := by
  have hd := root_constraints hX hY hx hy hg hf
  have hs := forced_symmetry hX hx hg hf
  have ht := forced_symmetry hY hy hg hf
  rcases (plane_test hX hY hs ht hx hd hU).mp hy with h|h
  · exact h.symm
  have hu := two_by_two (Uᵀ * X * U)
  rw [compression_square hX hs hx hU, h, zero_smul, zero_add] at hu
  exact (hT _ hu).elim

end BinaryRoots
