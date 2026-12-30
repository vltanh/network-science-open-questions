module

public import DiameterThree.Padded
public import DiameterThree.SpectralWeights
public import DiameterThree.LogBound
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

/-- An orthogonal eigenbasis, with eigenvectors in columns. -/
structure Axes (A U : Kernel V) (x : V → ℝ) : Prop where
  cols : Uᵀ * U = 1
  rows : U * Uᵀ = 1
  eqn : A * U = U * diagonal x

lemma axes (A : Kernel V) (hs : Aᵀ = A) : ∃ U x, Axes A U x := by
  have h : A.IsHermitian := by rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,hs]
  let U : Kernel V := h.eigenvectorUnitary
  refine ⟨U,h.eigenvalues,?_,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · ext i j
    rw [mul_diagonal,mul_comm]
    exact congrFun (h.mulVec_eigenvectorBasis j) i

variable {A U : Kernel V} {x : V → ℝ} {d : ℝ}

lemma Axes.norm (h : Axes A U x) (v : V) : ∑ i, (U v i)^2 = 1 := by
  simpa [Matrix.mul_apply,sq] using congrArg (fun N : Kernel V => N v v) h.rows

lemma Axes.colnorm (h : Axes A U x) (v : V) : ∑ i, (U i v)^2 = 1 := by
  simpa [Matrix.mul_apply,sq] using congrArg (fun N : Kernel V => N v v) h.cols

lemma Axes.spectrum (h : Axes A U x) (g : Flat A d) (i : V) : |x i| ≤ d := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun j => |U j i|) ⟨i,mem_univ _⟩
  have t : 0 < |U v i| := by
    by_contra! a
    have b (j : V) : U j i = 0 := abs_nonpos_iff.mp ((hv j (mem_univ _)).trans a)
    simpa [b] using h.colnorm i
  apply le_of_mul_le_mul_right _ t
  rw [mul_comm,← abs_mul,← Matrix.mul_diagonal,← h.eqn,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← g.row_i v,Finset.sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_nonneg (g.pos v j)]
  exact mul_le_mul_of_nonneg_left (hv j hj) (g.pos v j)


lemma Axes.square (h : Axes A U x) :
    (A*U)ᵀ * (A*U) = diagonal (fun i => (x i)^2) := by
  rw [h.eqn, transpose_mul, show (diagonal x)ᵀ = diagonal x by simp, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal x), h.cols, Matrix.mul_one, diagonal_mul_diagonal]
  simp [sq]

lemma Axes.rowSquare (h : Axes A U x) (hs : Aᵀ = A) (v : V) :
    ∑ i, ((A*U) v i)^2 = (A*A) v v := by
  have a : A * U * (A * U)ᵀ = A*A := by
    rw [transpose_mul,hs,← Matrix.mul_assoc,Matrix.mul_assoc A U,h.rows,Matrix.mul_one]
  rw [← a,Matrix.mul_apply]
  simp [sq]

lemma Axes.powers (h : Axes A U x) (hs : Aᵀ = A) (v : V) :
    (∑ i, (x i)^2*(U v i)^2) = (A*A) v v ∧
    (∑ i, (x i)^4*(U v i)^2) = (A*(A*(A*A))) v v := by
  have a := h.rowSquare hs v
  have b : Axes (A*A) U (fun i => x i*x i) :=
    ⟨h.cols,h.rows, by rw [Matrix.mul_assoc,h.eqn,← Matrix.mul_assoc,h.eqn,
      Matrix.mul_assoc,diagonal_mul_diagonal]⟩
  have c := b.rowSquare (by rw [transpose_mul,hs]) v
  rw [h.eqn] at a
  rw [b.eqn,Matrix.mul_assoc] at c
  constructor
  · rw [← a]; exact sum_congr rfl fun i _ => by rw [mul_diagonal]; ring
  · rw [← c]; exact sum_congr rfl fun i _ => by rw [mul_diagonal]; ring

lemma Axes.walk (h : Axes A U x) (d : ℝ) :
    Uᵀ * ball A d * U = diagonal (fun i => poly d (x i)) := by
  have a : Uᵀ * (A*U) = diagonal x := by
    rw [h.eqn,← Matrix.mul_assoc,h.cols,Matrix.one_mul]
  have b : Uᵀ * (A*A*U) = diagonal (fun i => x i*x i) := by
    rw [Matrix.mul_assoc A A, h.eqn,← Matrix.mul_assoc A U,← Matrix.mul_assoc, a,
      diagonal_mul_diagonal]
  have c : Uᵀ * (A*(A*A)*U) = diagonal (fun i => x i*x i*x i) := by
    rw [← Matrix.mul_assoc A,Matrix.mul_assoc (A*A) A,h.eqn,← Matrix.mul_assoc (A*A) U,
      ← Matrix.mul_assoc,b,diagonal_mul_diagonal]
  rw [Matrix.mul_assoc]
  simp only [ball, add_mul,sub_mul,Matrix.smul_mul,Matrix.one_mul,mul_add,mul_sub,
    Matrix.mul_smul,c,b,a,h.cols]
  ext i j
  by_cases t : i = j
  · subst j; simp [poly];ring
  · simp [t]

end DiameterThree.Compress
