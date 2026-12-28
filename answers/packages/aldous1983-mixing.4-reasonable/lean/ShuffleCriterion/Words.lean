module

public import ShuffleCriterion.Defs

@[expose] public section
open Finset
open scoped Classical Fin.CommRing
noncomputable section

namespace ShuffleCriterion

private lemma add_squares {I : Type} [Fintype I] (a b : I → ℝ) (k m : ℕ) (C : ℝ)
    (hc : 0 ≤ C) (ha : ∑ i, a i ^ 2 ≤ (k : ℝ) ^ 2 * C)
    (hb : ∑ i, b i ^ 2 ≤ (m : ℝ) ^ 2 * C) :
    ∑ i, (a i + b i) ^ 2 ≤ ((k + m : ℕ) : ℝ) ^ 2 * C := by
  have h1 : (∑ i, a i * b i) ^ 2 ≤ ((k : ℝ) * m * C) ^ 2 :=
    (sum_mul_sq_le_sq_mul_sq univ a b).trans
      ((mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
        (by ring))
  have h2 : ∑ i, a i * b i ≤ (k : ℝ) * m * C :=
    le_of_sq_le_sq h1 (by positivity)
  simp only [add_sq, sum_add_distrib, Nat.cast_add]
  have h3 : ∑ i, 2 * a i * b i = 2 * ∑ i, a i * b i := by
    simp only [mul_assoc, mul_sum]
  linarith

variable {G : Type} [Group G] [Fintype G] {T : ℕ}

private lemma inverse_cost (F : Fin (T + 1) → G → ℝ) (g : G) (z : ℤ) :
    cost F g⁻¹ (-z) = cost F g z := by
  unfold cost
  rw [← Equiv.sum_comp (Equiv.addRight (z : Fin (T + 1)))
    (fun i => ∑ x, (F i (x * (g⁻¹)⁻¹) - F (i + ((-z : ℤ) : Fin (T + 1))) x) ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight g⁻¹)
    (fun x => (F ((Equiv.addRight (z : Fin (T + 1))) i) (x * (g⁻¹)⁻¹) -
      F ((Equiv.addRight (z : Fin (T + 1))) i + ((-z : ℤ) : Fin (T + 1))) x) ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  simp [sub_sq_comm]

private lemma mul_cost (F : Fin (T + 1) → G → ℝ) (g h : G) (z w : ℤ)
    (k m : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hg : cost F g z ≤ (k : ℝ) ^ 2 * C) (hh : cost F h w ≤ (m : ℝ) ^ 2 * C) :
    cost F (g * h) (z + w) ≤ ((k + m : ℕ) : ℝ) ^ 2 * C := by
  let a (p : Fin (T + 1) × G) := F p.1 (p.2 * h⁻¹ * g⁻¹) -
    F (p.1 + (z : Fin (T + 1))) (p.2 * h⁻¹)
  let b (p : Fin (T + 1) × G) := F (p.1 + (z : Fin (T + 1))) (p.2 * h⁻¹) -
    F (p.1 + (z : Fin (T + 1)) + (w : Fin (T + 1))) p.2
  have ha : ∑ p, a p ^ 2 = cost F g z := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp (Equiv.mulRight h⁻¹) fun x =>
      (F i (x * g⁻¹) - F (i + (z : Fin (T + 1))) x) ^ 2
  have hb : ∑ p, b p ^ 2 = cost F h w := by
    rw [Fintype.sum_prod_type]
    exact Equiv.sum_comp (Equiv.addRight (z : Fin (T + 1))) fun i =>
      ∑ x, (F i (x * h⁻¹) - F (i + (w : Fin (T + 1))) x) ^ 2
  refine le_trans (le_of_eq ?_) (add_squares a b k m C hc (ha.trans_le hg) (hb.trans_le hh))
  rw [Fintype.sum_prod_type]
  simp only [a, b, sub_add_sub_cancel, cost, mul_inv_rev, mul_assoc, Int.cast_add, add_assoc]

/-- Displacements grow at most linearly in word length in the square root norm. See `lem:propagation`. -/
theorem propagation {G : Type} [Group G] [Fintype G] (T : ℕ)
    (F : Fin (T + 1) → G → ℝ) (A : Set G) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ g ∈ A, cost F g 1 ≤ C) (g : G) (z : ℤ) (k : ℕ) (hw : Word A g z k) :
    cost F g z ≤ (k : ℝ) ^ 2 * C := by
  induction hw with
  | empty => simp [cost]
  | letter g h => simpa using ha g h
  | inv _ ih => rw [inverse_cost]; exact ih
  | mul _ _ ih ij => exact mul_cost _ _ _ _ _ _ _ _ hC ih ij

end ShuffleCriterion
