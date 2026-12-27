module

public import PathMinors.Lists

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

/-- Target columns in their source slots, and coordinate columns elsewhere. -/
def board (P : Matrix V V R) (U : Finset V) (τ : Perm V) : Matrix V V R :=
  Matrix.of fun i j => if j ∈ U then P i (τ j) else if i = j then 1 else 0

theorem board_det (P : Matrix V V R) (U : Finset V) (τ : Perm V) :
    (board P U τ).det = minor P U τ := by
  let e := Equiv.sumCompl (fun x => x ∈ U)
  let a := P.submatrix (fun x : U => x.val) (fun x : U => τ x.val)
  let b := P.submatrix (fun x : {x // x ∉ U} => x.val) (fun x : U => τ x.val)
  have h : (board P U τ).submatrix e e = Matrix.fromBlocks a 0 b 1 := by
    ext (i | i) (j | j)
    · simp [a, e, board, Equiv.sumCompl, j.property]
    · have h : i.val ≠ j.val := by
        intro h
        exact j.property (h ▸ i.property)
      simp [e, board, Equiv.sumCompl, j.property, h]
    · simp [b, e, board, Equiv.sumCompl, j.property]
    · simp [e, board, Equiv.sumCompl, j.property, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one]
  rfl

theorem board_full (P : Matrix V V R) : minor P univ 1 = P.det := by
  rw [← board_det]
  have e : board P univ 1 = P := by ext; simp [board]
  rw [e]

/-- The signed sum of marked cycle covers with stays is the identity term. See `lem:unit`. -/
theorem mark_det (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D) :
    (Matrix.of (edge A D)).det = 1 := by
  rw [Matrix.det_apply', sum_eq_single (1 : Perm V)]
  · simp [edge]
  · intro σ _ ne
    have ex : ∃ i, σ i ≠ i ∧ ¬ D (σ i) i := by
      by_contra e
      push Not at e
      exact ne (h.2 σ e)
    obtain ⟨i, hi, a⟩ := ex
    rw [prod_eq_zero (mem_univ i) (by simp [edge, hi, a]), mul_zero]
  · simp

/-- The terminal sum in a single target column. -/
def residual (A : Matrix V V R) (D : V → V → Prop) : Matrix V V R :=
  Matrix.of fun i j => ∑ l ∈ tips D i j, signed A i l

theorem residual_apply (A : Matrix V V R) (D : V → V → Prop) (i j : V) :
    residual A D i j = paths A i j - ∑ k, if D i k then A i k * paths A k j else 0 :=
  local_cancel A D i j

theorem left_action (A P : Matrix V V R) {D : V → V → Prop} (h : Acyclic D) (i j : V) :
    (Matrix.of (edge A D) * P) i j = P i j - ∑ k, if D i k then A i k * P k j else 0 := by
  have u : P i j = ∑ k, if i = k then P k j else 0 := by simp
  rw [Matrix.mul_apply, u, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  by_cases a : i = k
  · subst k
    simp [edge, h.1 i]
  by_cases d : D i k <;> simp [edge, a, d]

theorem action (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D)
    (U : Finset V) (τ : Perm V) (i j : V) :
    (Matrix.of (edge A D) * board (paths A) U τ) i j =
      if j ∈ U then residual A D i (τ j) else edge A D i j := by
  by_cases a : j ∈ U
  · rw [left_action A _ h, ite_eq_left a, residual_apply]
    simp [board, a]
  · simp [Matrix.mul_apply, board, a, mul_ite]

theorem minor_sum (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D)
    (U : Finset V) (τ : Perm V) :
    minor (paths A) U τ = ∑ σ : Perm V, (Perm.sign σ : ℤ) * ∏ j,
      if j ∈ U then residual A D (σ j) (τ j) else edge A D (σ j) j := by
  have e := Matrix.det_mul (Matrix.of (edge A D)) (board (paths A) U τ)
  rw [mark_det A h, one_mul, board_det, Matrix.det_apply'] at e
  simp_rw [action A h] at e
  exact e.symm

end PathMinors
