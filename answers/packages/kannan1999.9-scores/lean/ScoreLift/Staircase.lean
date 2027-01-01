module

public import ScoreLift.Polynomial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
open Finset Matrix MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace ScoreLift

/-- Reversing both alternants gives Vandermonde matrices in the squared and
ordinary variables. Their polynomial quotient records the tournament scores.
See `thm:staircase`. -/
theorem staircase (n : ℕ) :
    let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)
    let U := (Matrix.vandermonde (fun i => X i ^ 2)).det
    let V := (Matrix.vandermonde X).det
    V ≠ 0 ∧ ∃ P : MvPolynomial (Fin n) ℤ,
      U = V * P ∧ (∀ Q, U = V * Q → Q = P) ∧
      P = (∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        (X e.1 + X e.2)) ∧
      ∀ s : Fin n → ℕ, P.coeff (Finsupp.equivFunOnFinite.symm s) =
        (Nat.card (Fiber s) : ℤ) := by
  intro x U V
  let P := ∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
    (x e.1 + x e.2)
  have nonzero : V ≠ 0 := det_vandermonde_ne_zero_iff.mpr X_injective
  have prod : P = ∏ i, ∏ j ∈ Ioi i, (x i + x j) := by
    unfold P
    rw [prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    have same : Ioi i = (univ : Finset (Fin n)).filter (fun j => i < j) := by
      ext j; simp
    rw [same, prod_filter]
  have det : U = V * P := by
    unfold U V
    rw [det_vandermonde, det_vandermonde, prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    ring
  refine ⟨nonzero, P, det, fun Q h => mul_left_cancel₀ nonzero (h.symm.trans det), rfl, ?_⟩
  intro s
  let F := (∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
    (X e.1 + X e.2 : MvPolynomial (Fin n) ℕ))
  have mapP : P = MvPolynomial.map (Nat.castRingHom ℤ) F := by
    simp [F, map_prod, x, P]
  have val : F.coeff (Finsupp.equivFunOnFinite.symm s) = Nat.card (Fiber s) := coefficient s
  rw [mapP, coeff_map, val]
  simp

end ScoreLift
