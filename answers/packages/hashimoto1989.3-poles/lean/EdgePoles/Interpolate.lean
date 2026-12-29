module

public import EdgePoles.Determinant

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgePoles

variable {V : Type}

/-- Interpolation from the diagonal residues. See `thm:interpolation`. -/
theorem prescribe {I : Type} [Fintype I] [DecidableEq I] (w a s : I → ℂ)
    (ha : Function.Injective a) (hr : ∀ i, residue a w i = ∏ j, (a i - s j)) :
    (-(sumRank w * Matrix.diagonal a)).charpoly = target s := by
  apply Polynomial.eq_of_degree_le_of_eval_index_eq univ ha.injOn
  · simp [Matrix.charpoly_degree_eq_dim]
  · change _ = (Lagrange.nodal univ s).degree
    rw [Polynomial.degree_eq_natDegree Lagrange.nodal_ne_zero,
      Lagrange.natDegree_nodal, Matrix.charpoly_degree_eq_dim, card_univ]
  · exact (Matrix.charpoly_monic _).trans (Polynomial.monic_prod_X_sub_C s univ).symm
  · intro i _
    simp [atPole, hr, target, Polynomial.eval_prod]

end EdgePoles
