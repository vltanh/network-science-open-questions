module

public import BinaryRoots.Dimension
public import BinaryRoots.Plane

public section

open Matrix

namespace BinaryRoots

variable {I : Type*} [Fintype I] [DecidableEq I] {a : I → ℝ}

private lemma diagonal_compression {H : Matrix I I ℝ}
    (ha : H * H = diagonal a) (hi : Function.Injective a) : H = diagonal H.diag := by
  have hc := (commutes_square ha).eq
  ext i j
  by_cases he : i = j
  · simp [he]
  have hm := congrArg (fun A => A i j) hc
  simp only [mul_diagonal, diagonal_mul] at hm
  have hz : H i j * (a j - a i) = 0 := by rw [mul_sub, hm, mul_comm, sub_self]
  have heq := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hi.ne (Ne.symm he)))
  rw [heq, diagonal_apply_ne _ he]

private lemma diagonal_values {H : Matrix I I ℝ}
    (ha : H * H = diagonal a) (hi : Function.Injective a) : ∀ i, H.diag i ^ 2 = a i := by
  have e := diagonal_compression ha hi
  intro i
  have h := congrArg (fun A => A i i) ha
  rw [e] at h
  simpa [Matrix.diagonal_mul_diagonal, sq] using h

/-- With distinct residual eigenvalues, a signed sum test suffices. -/
theorem spectral_test {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} (hX : Binary X) (hY : Binary Y)
    (hx : X * X = B) (hy : Y * Y = B) (hg : excess B = 0) (hf : FewZeros B)
    {U : Matrix V I ℝ} (hU : Frame B U)
    (ha : Uᵀ * B * U = diagonal a) (hi : Function.Injective a)
    {t : ℝ} (htr : (Uᵀ * X * U).trace = t)
    (ht : ∀ x y : I → ℝ, (∀ i, x i ^ 2 = a i) → (∀ i, y i ^ 2 = a i) →
      (∑ i, x i) = t → (∑ i, y i) = t → x = y) : X = Y := by
  have hd := root_constraints hX hY hx hy hg hf
  have he := trace_compression hd hU
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at he
  have hu := (compression_square hX (forced_symmetry hX hx hg hf) hx hU).trans ha
  have hv := (compression_square hY (forced_symmetry hY hy hg hf) hy hU).trans ha
  have ed := ht _ _ (diagonal_values hu hi) (diagonal_values hv hi) htr (he.symm.trans htr)
  apply compressed_equal hd hU
  exact (diagonal_compression hu hi).trans
    ((congrArg Matrix.diagonal ed).trans (diagonal_compression hv hi).symm)

end BinaryRoots
