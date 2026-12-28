module

public import ExcessSolver.Defs

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


lemma coeff_D (f : S) (d : ℕ) : coeff d (D f) = (d:ℚ) * coeff d f := by
  cases d with
  | zero => simp [D, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [D, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma sub_origin (f : S) (hf : coeff 0 f = 1) (p : P) :
    coeff 0 (sub f p) = origin p := by
  rw [coeff_zero_eq_constantCoeff_apply] at hf ⊢
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub, origin]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i h =>
    rw [map_mul, map_mul, h, map_mul]
    fin_cases i <;> norm_num [sub, origin, D, hf, MvPolynomial.eval₂Hom_X']

private lemma lower (p : P) (f g : S) (n : ℕ)
    (he : ∀ i < n, coeff i f = coeff i g) :
    ∀ i < n, coeff i (sub f p) = coeff i (sub g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add p q hp hq =>
    intro i hi
    rw [map_add, map_add, map_add, map_add, hp i hi, hq i hi]
  | mul_X p i h =>
    intro k hk
    rw [map_mul (sub f), map_mul (sub g), coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro t ht
    rw [mem_antidiagonal] at ht
    rw [h t.1 (by omega)]
    have hi := he t.2 (by omega)
    fin_cases i <;> norm_num [sub, MvPolynomial.eval₂Hom_X', coeff_D, hi]

private lemma edge (a b c : S) (n : ℕ) (he : ∀ i < n, coeff i a = coeff i b) :
    coeff n (a*c) - coeff n (b*c) = (coeff n a - coeff n b) * coeff 0 c := by
  rw [coeff_mul, coeff_mul, ← sum_sub_distrib,
      sum_eq_single_of_mem (n,0) (mem_antidiagonal.mpr (by simp))]
  · rw [sub_mul]
  · intro t ht ht'
    rw [mem_antidiagonal] at ht
    have hi : t.1 < n := by
      by_contra! h
      exact ht' (Prod.ext (by omega) (by omega))
    rw [he _ hi, sub_self]

private lemma gen_response (i : Fin 3) (f g : S) (n : ℕ) :
    coeff n (sub f (MvPolynomial.X i)) - coeff n (sub g (MvPolynomial.X i)) =
      pivot (MvPolynomial.X i) n * (coeff n f - coeff n g) := by
  fin_cases i <;> norm_num [sub, MvPolynomial.eval₂Hom_X', coeff_D, pivot, part,
    MvPolynomial.pderiv_X, Pi.single_apply]
  ring

/-- The pivot measures the first possible change under substitution. See `lem:response`. -/
theorem response (p : P) (f g : S) (n : ℕ) (hn : 0 < n)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (he : ∀ i < n, coeff i f = coeff i g) :
    coeff n (sub f p) - coeff n (sub g p) =
      pivot p n * (coeff n f - coeff n g) := by
  have _ := hn
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub, pivot, part]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add]
    simp only [pivot, part, map_add] at *
    linear_combination hp + hq
  | mul_X p i hp =>
    let q : P := MvPolynomial.X i
    have hq := gen_response i f g n
    have ha := edge (sub f p) (sub g p) (sub f q) n (lower p f g n he)
    have hb := edge (sub f q) (sub g q) (sub g p) n (lower q f g n he)
    rw [hp, sub_origin f hf] at ha
    rw [hq, sub_origin g hg, mul_comm (sub f q), mul_comm (sub g q)] at hb
    rw [map_mul (sub f), map_mul (sub g)]
    dsimp only [q] at ha hb
    simp only [pivot, part, MvPolynomial.pderiv_mul, map_add, map_mul] at ha hb ⊢
    linear_combination ha + hb

end ExcessSolver
