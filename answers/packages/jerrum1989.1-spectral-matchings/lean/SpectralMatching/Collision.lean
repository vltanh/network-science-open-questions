module

public import SpectralMatching.SwitchTotal
public import SpectralMatching.SwitchReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {σ : V → V} {β : ℝ}

/-- Entries of the unrestricted (k+1)-step walk with transition P followed by σ. -/
noncomputable def unrestricted (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, x, z => P x (σ z)
  | k+1, x, z => ∑ y, P x (σ y) * unrestricted P σ k y z

/-- Includes the zero-step identity transition. -/
noncomputable def walk (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, x, z => if x = z then 1 else 0
  | k+1, x, z => unrestricted P σ k x z

namespace Switching

omit [DecidableEq V] in
theorem perm_row (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (x : V) :
    ∑ y, P x (σ y) = 1 :=
  (Equiv.sum_comp (⟨σ, σ, hi, hi⟩ : V ≃ V) (P x)).trans (row x)

omit [DecidableEq V] in
theorem unrestricted_le (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (k : ℕ) (x z : V) :
    unrestricted P σ k x z ≤ β := by
  induction k generalizing x with
  | zero => exact cap _ _
  | succ k ih =>
    rw [unrestricted]
    refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (hp x (σ y)))).trans ?_
    rw [← sum_mul, perm_row row hi, one_mul]

theorem simple_le (hp : ∀ x y, 0 ≤ P x y) (σ : V → V) (k : ℕ)
    (F : Finset V) (x z : V) :
    bridge P σ (k+1) F x z ≤ unrestricted P σ k x z := by
  induction k generalizing F x with
  | zero =>
    rw [bridge, unrestricted]
    split
    · exact hp _ _
    simp only [bridge]
    rw [sum_eq_single z]
    · split
      · simp
      · simpa using hp x (σ z)
    · intro y _ h
      simp [h]
    · simp
  | succ k ih =>
    rw [bridge, unrestricted]
    have h := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (ih (insert x (insert (σ x) F)) y) (hp x (σ y))
    split
    · exact (sum_nonneg fun y _ => mul_nonneg (hp _ _) (walk_nonneg hp _ _ _ _ _)).trans h
    · exact h

end Switching

/-- The first-step exclusion test charges at most β² for each forbidden intermediate site. -/
theorem collision_loss (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (k : ℕ)
    (F : Finset V) (x z : V) (hx : x ∉ F) (hz : z ∉ F) (ne : x ≠ z) (hn : σ x ≠ z) :
    unrestricted P σ k x z ≤ bridge P σ (k+1) F x z +
      (k : ℝ) * (F.card + (k : ℝ) + 3) * β^2 := by
  induction k generalizing F x with
  | zero =>
    rw [unrestricted, bridge, ite_eq_right hx, sum_eq_single z]
    · simp [bridge, ne.symm, hn.symm, hz]
    · intro y _ h
      simp [bridge, h]
    · simp
  | succ k ih =>
    let T := insert x (insert (σ x) F)
    let B := insert z (insert (σ z) T)
    have hz' : z ∉ T := by simp [T, hz, ne.symm, hn.symm]
    let b := (k : ℝ) * (T.card + (k : ℝ) + 3) * β^2
    have hb : 0 ≤ b := by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))) (sq_nonneg _)
    have step (y : V) :
        P x (σ y) * unrestricted P σ k y z ≤ P x (σ y) * bridge P σ (k+1) T y z +
          P x (σ y) * b + if y ∈ B then β^2 else 0 := by
      by_cases hy : y ∈ B
      · rw [ite_eq_left hy]
        have hβ := (hp x (σ y)).trans (cap x (σ y))
        have h := (mul_le_mul_of_nonneg_left
          (Switching.unrestricted_le hp cap row hi k y z) (hp x (σ y))).trans
          (mul_le_mul_of_nonneg_right (cap x (σ y)) hβ)
        rw [sq]
        exact h.trans (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg (hp _ _) (Switching.walk_nonneg hp _ _ _ _ _)) (mul_nonneg (hp _ _) hb)))
      · rw [ite_eq_right hy, add_zero, ← mul_add]
        simp only [B, mem_insert, not_or] at hy
        exact mul_le_mul_of_nonneg_left (ih T y hy.2.2 hz' hy.1
          (fun e => hy.2.1 (by rw [← e, hi y]))) (hp _ _)
    rw [unrestricted, bridge, ite_eq_right hx]
    refine (sum_le_sum (fun y _ => step y)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, Switching.perm_row row hi,
      one_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, add_assoc]
    refine add_le_add le_rfl ?_
    have ht : (T.card : ℝ) ≤ F.card + (2 : ℝ) := by
      have h : T.card ≤ F.card + 2 := by
        unfold T
        have := card_insert_le x (insert (σ x) F)
        have := card_insert_le (σ x) F
        omega
      exact_mod_cast h
    have hB : (B.card : ℝ) ≤ T.card + (2 : ℝ) := by
      have h : B.card ≤ T.card + 2 := by
        unfold B
        have := card_insert_le z (insert (σ z) T)
        have := card_insert_le (σ z) T
        omega
      exact_mod_cast h
    unfold b
    rw [← add_mul, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end SpectralMatching
