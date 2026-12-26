module

public import BalancedNets.Pairing
import Mathlib.Tactic.Ring

/-! Resample selected rows of the product law before averaging over assignments. -/

@[expose] public section

namespace BalancedNets

open Finset Function

variable {V : Type*} [DecidableEq V]

/-- Exchange one row with an independent extra row. -/
private def exchange (u : V) : Equiv.Perm (Net V × Finset V) where
  toFun w := (update w.1 u w.2, w.1 u)
  invFun w := (update w.1 u w.2, w.1 u)
  left_inv w := by simp [update_idem]
  right_inv w := by simp [update_idem]

private def blank (g : Net V) (u v : V) : Net V :=
  update (update g u ∅) v ∅

private lemma install (g : Net V) {u v : V} (huv : u ≠ v) (A B : Finset V) :
    join (blank g u v) u v A B = update (update g u A) v B := by
  funext x
  by_cases hx : x = u
  · subst x
    simp [join, add, blank, huv]
  by_cases hy : x = v
  · subst x
    simp [join, add, blank, hx]
  simp [join, add, blank, hx, hy]

variable [Fintype V] (p : Draw V)

private lemma mass_exchange (d : V → ℕ) (u : V) (a : ℕ) (g : Net V) (A : Finset V) :
    mass p d g * row p a A =
      mass p (update d u a) (update g u A) * row p (d u) (g u) := by
  unfold mass
  rw [← prod_erase_mul _ _ (mem_univ u), ← prod_erase_mul _ (fun x =>
    row p (update d u a x) (update g u A x)) (mem_univ u)]
  have he : ∏ x ∈ univ.erase u, row p (update d u a x) (update g u A x) =
      ∏ x ∈ univ.erase u, row p (d x) (g x) := by
    apply prod_congr rfl
    intro x hx
    simp [(mem_erase.mp hx).1]
  rw [he, update_self, update_self]
  ring

private lemma resample (d : V → ℕ) (u : V) (a : ℕ) (f : Net V → ℝ) :
    ∑ g, mass p (update d u a) g * f g =
      ∑ g, mass p d g * ∑ A, row p a A * f (update g u A) := by
  have he : ∑ g, ∑ A, mass p (update d u a) g * (row p (d u) A * f g) =
      ∑ g, mass p (update d u a) g * f g := by
    simp only [← mul_sum, ← sum_mul, row_sum, one_mul]
  rw [← he]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (exchange u)
  rintro ⟨g, A⟩
  change mass p d g * (row p a A * f (update g u A)) =
    mass p (update d u a) (update g u A) * (row p (d u) (g u) * f (update g u A))
  rw [← mul_assoc, mass_exchange, mul_assoc]

private lemma loss_put (S T : Finset V) (n : ℕ) (d : V → ℕ) {u v : V}
    (huv : u ≠ v) (a b : ℕ) :
    loss p S T n (put d u v a b) =
      ∑ g, mass p d g * pair p a b (trial (blank g u v) u v S T n) := by
  unfold loss put
  rw [resample, resample]
  simp only [pair, trial, install _ huv]

/-- Difference of the sums of conditional failure probabilities for both orders. -/
noncomputable def difference (S T : Finset V) (n : ℕ) (d : V → ℕ) (u v : V) (a b : ℕ) : ℝ :=
  loss p S T n (put d u v (a + 1) b) + loss p S T n (put d u v b (a + 1)) -
    (loss p S T n (put d u v a (b + 1)) + loss p S T n (put d u v (b + 1) a))

private lemma difference_eq (S T : Finset V) (n : ℕ) (d : V → ℕ)
    {u v : V} (huv : u ≠ v) (a b : ℕ) :
    difference p S T n d u v a b =
      ∑ g, mass p d g * delta p a b (trial (blank g u v) u v S T n) := by
  simp only [difference, loss_put p S T n d huv, delta, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib]

lemma difference_nonneg (S T : Finset V) (n : ℕ) (d : V → ℕ) {u v : V}
    (huv : u ≠ v) {a b : ℕ} (hab : b ≤ a) :
    0 ≤ difference p S T n d u v a b := by
  rw [difference_eq p S T n d huv]
  exact sum_nonneg fun g _ => mul_nonneg (mass_nonneg p d g) (delta_nonneg p hab _ _ _ _ _ _)

/-- The fixed rows that all miss the target set already give this much improvement. -/
lemma difference_lower (S T : Finset V) (hst : Disjoint S T) {n : ℕ}
    (ht : 0 < n) (d : V → ℕ) {u v : V} (huv : u ≠ v) {a b : ℕ} (hab : b ≤ a) :
    (bit (u ∈ S ∧ v ∈ T) + bit (v ∈ S ∧ u ∈ T)) *
      (cap p Tᶜ ^ (∑ x, d x) * gain a b (cap p Tᶜ) 1) ≤
      difference p S T n d u v a b := by
  by_cases h : u ∈ S ∧ v ∈ T ∨ v ∈ S ∧ u ∈ T
  · have hone : bit (u ∈ S ∧ v ∈ T) + bit (v ∈ S ∧ u ∈ T) = 1 := by
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · simp [hu, hv, disjoint_left.mp hst hu]
      · simp [hu, hv, disjoint_left.mp hst hv]
    rw [hone, one_mul, ← mass_inside, sum_mul, difference_eq p S T n d huv]
    apply sum_le_sum
    intro g _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg p _ _)
    by_cases hg : ∀ x, g x ⊆ Tᶜ
    · have hb : ∀ x, blank g u v x ⊆ Tᶜ := by
        intro x
        simp only [blank, update_apply]
        split_ifs <;> first | exact empty_subset _ | exact hg x
      rw [bit_of_true hg, one_mul, delta_clear p hab h hst ht hb]
    · rw [bit_of_false hg, zero_mul]
      exact delta_nonneg p hab _ _ _ _ _ _
  · rw [bit_of_false (not_or.mp h).1, bit_of_false (not_or.mp h).2, zero_add, zero_mul]
    exact difference_nonneg p S T n d huv hab

end BalancedNets
