module

public import NetAccuracy.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First and second moments of a prefix of a uniformly permuted degree list. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n : ℕ}

private lemma uniform_degree (d : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ i) : ℝ)) = density d := by
  have he (j : Fin (n+1)) :
      (𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ j) : ℝ)) =
      𝔼 σ : Equiv.Perm (Fin (n+1)), (d (σ i) : ℝ) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    simp
  have h (σ : Equiv.Perm (Fin (n+1))) : (𝔼 j, (d (σ j) : ℝ)) = density d :=
    Fintype.expect_equiv σ _ (fun i => (d i : ℝ)) (fun _ => rfl)
  have hc := expect_comm (univ : Finset (Fin (n+1))) univ
    (fun j (σ : Equiv.Perm (Fin (n+1))) => (d (σ j) : ℝ))
  simpa only [he, h, Fintype.expect_const] using hc

lemma prefix_mean (d : Fin (n+1) → ℕ) {r : ℕ} (hr : r ≤ n+1) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (budget (d ∘ σ) r : ℝ)) = r * density d := by
  have hs (σ : Equiv.Perm (Fin (n+1))) :
      (budget (d ∘ σ) r : ℝ) = ∑ i : Fin (n+1) with i.val < r, (d (σ i) : ℝ) := by
    simp only [budget, Function.comp_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_filter]
  simp_rw [hs, expect_sum_comm, uniform_degree, sum_const, nsmul_eq_mul, prefix_card hr]

private noncomputable def dev (d : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) : ℝ := (d (σ i) : ℝ) - density d

private lemma dev_zero (d : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    ∑ i, dev d σ i = 0 := by
  unfold dev density
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_mul_expect]
  rw [Equiv.sum_comp σ (fun i => (d i : ℝ)), sub_self]

private noncomputable def cov (d : Fin (n+1) → ℕ) (i j : Fin (n+1)) :=
  𝔼 σ, dev d σ i * dev d σ j

private lemma cov_off (d : Fin (n+1) → ℕ) {i j : Fin (n+1)} (hij : i ≠ j) :
    cov d i j ≤ 0 := by
  have he (k : Fin (n+1)) (h : i ≠ k) : cov d i k = cov d i j := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j k))
    intro σ
    simp [dev, Equiv.swap_apply_of_ne_of_ne hij h]
  have hsum : ∑ k, cov d i k = 0 := by
    unfold cov
    rw [← expect_sum_comm]
    simp_rw [← mul_sum, dev_zero, mul_zero, Fintype.expect_const]
  by_contra! h
  have hn (k : Fin (n+1)) : 0 ≤ cov d i k := by
    by_cases hi : i = k
    · subst k
      exact expect_nonneg fun σ _ => mul_self_nonneg _
    rw [he k hi]
    exact h.le
  have h' := single_le_sum (f := cov d i) (fun k _ => hn k) (mem_univ j)
  exact h.not_ge (h'.trans_eq hsum)

private lemma cov_diag (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B) (i : Fin (n+1)) :
    cov d i i ≤ B * density d := by
  have h (σ : Equiv.Perm (Fin (n+1))) :
      dev d σ i * dev d σ i ≤ ((B : ℝ) - 2*density d) * d (σ i) + density d ^ 2 := by
    unfold dev
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd (σ i)) : (d (σ i) : ℝ) ≤ B)
      (Nat.cast_nonneg (d (σ i)))]
  apply (expect_le_expect (s := univ) (fun σ _ => h σ)).trans
  rw [expect_add_distrib, ← mul_expect, uniform_degree, Fintype.expect_const]
  nlinarith [sq_nonneg (density d)]

/-- The variance of the total degree on the first r discoveries is bounded
by r times the population mean and the degree cap. -/
theorem prefix_moment (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B)
    (r : ℕ) (hr : r ≤ n+1) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), ((budget (d ∘ σ) r : ℝ) - r * density d)^2) ≤
      r * (B * density d) := by
  let S := univ.filter (fun i : Fin (n+1) => i.val < r)
  have hc : S.card = r := prefix_card hr
  have he (σ : Equiv.Perm (Fin (n+1))) :
      (budget (d ∘ σ) r : ℝ) - r * density d = ∑ i ∈ S, dev d σ i := by
    unfold dev
    rw [sum_sub_distrib, sum_const, hc, nsmul_eq_mul]
    simp only [S, budget, Function.comp_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      sum_filter]
  simp_rw [he, sq, sum_mul_sum, expect_sum_comm]
  change (∑ i ∈ S, ∑ j ∈ S, cov d i j) ≤ _
  rw [← hc, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  apply le_trans _ (cov_diag d B hd i)
  rw [← add_sum_erase S (cov d i) hi]
  apply add_le_of_nonpos_right
  exact sum_nonpos (fun j hj => cov_off d (mem_erase.mp hj).1.symm)

end NetAccuracy
