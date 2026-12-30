module

public import MayerRatios.TridiagonalOrtho

@[expose] public section

namespace MayerRatios.Threshold.Spectral

open Finset InnerProductSpace
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v Q : ℕ → E} {T : E →ₗ[ℝ] E} {B : ℝ}

/-- Bessel's inequality controls the compression to a finite principal block. -/
lemma compression (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hb : ∀ x, inner ℝ (T x) (T x) ≤ B^2 * inner ℝ x x) (hQ : Orthonormal ℝ Q)
    (n : ℕ) (c : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, entry T Q i j * c j)^2 ≤ B^2 * ∑ i : Fin n, c i^2 := by
  let q := Q ∘ (Fin.val : Fin n → ℕ)
  have hq : Orthonormal ℝ q := hQ.comp _ Fin.val_injective
  let x := ∑ i : Fin n, c i • q i
  have hx : inner ℝ x x = ∑ i : Fin n, c i^2 := by
    rw [show inner ℝ x x = _ from hq.inner_sum c c univ]
    simp [sq]
  have he (i : Fin n) : inner ℝ (q i) (T x) = ∑ j : Fin n, entry T Q i j * c j := by
    rw [← hT]
    unfold x
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right,mul_comm]
    rfl
  have hp := hq.sum_inner_products_le (s := univ) (T x)
  simp only [he,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq] at hp
  exact hp.trans ((hb x).trans_eq (by rw [hx]))

/-- In the orthonormal basis of successive spans, a symmetric shift is tridiagonal. -/
lemma model (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hb : ∀ x, inner ℝ (T x) (T x) ≤ B^2 * inner ℝ x x)
    (hs : ∀ i, T (v i) = v (i+1)) (h₀ : inner ℝ (v 0) (v 0) = 1)
    (hv : LinearIndependent ℝ v) :
    ∃ J, JacobiModel (fun n => inner ℝ (v 0) (v n)) B J := by
  let Q := gramSchmidtNormed ℝ v
  have hQ : Orthonormal ℝ Q := gramSchmidtNormed_orthonormal hv
  have hinit : Q 0 = v 0 := initial h₀
  have hstep := step_span hs
  refine ⟨entry T Q,symmetry hT Q,band hQ hstep,compression hT hb hQ,fun n => ?_⟩
  rw [column hT hs hQ hinit hstep,hinit]

/-- Use the norm induced by a positive definite form on an algebraic vector space. -/
lemma core_model {V : Type} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (S : V →ₗ[ℝ] V) (w : ℕ → V)
    (hS : ∀ x y, c.inner (S x) y = c.inner x (S y))
    (hb : ∀ x, c.inner (S x) (S x) ≤ B^2 * c.inner x x)
    (hs : ∀ i, S (w i) = w (i+1)) (h₀ : c.inner (w 0) (w 0) = 1)
    (hw : LinearIndependent ℝ w) :
    ∃ J, JacobiModel (fun n => c.inner (w 0) (w n)) B J := by
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact model (T := S) (v := w) hS hb hs h₀ hw

end
end MayerRatios.Threshold.Spectral
