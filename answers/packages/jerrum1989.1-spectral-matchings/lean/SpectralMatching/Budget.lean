module

public import SpectralMatching.Contact
import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {σ : V → V} {r : ℕ → ℝ}

/-- A collision at times i and i+g with j steps still to go. Distinct endpoint
orbits rule out the case i = j = 0. -/
noncomputable def charge (r : ℕ → ℝ) (i g j : ℕ) : ℝ :=
  if i + j = 0 then 0 else r g * (min (r i) (r j) + min (r i) (r j))

/-- The total charge over pairs of times, starting with the first i steps unrestricted. -/
noncomputable def budget (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, i => budget r k (i+1) + ∑ a ∈ range (k+1), charge r i (a+1) (k-a)

namespace Switching

theorem col_stoch (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (σ : V → V) (k : ℕ) (z : V) : ∑ x, walk P σ k x z = 1 := by
  cases k with
  | zero => simp [walk]
  | succ k => exact column_sum sym row σ k z

theorem middle (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V) (i j : ℕ) (e : V ≃ V) :
    ∑ w, walk P σ i x w * walk P σ j (e w) z ≤ min (r i) (r j) := by
  apply le_min
  · refine (sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_right (cap i x w) (walk_ge hp σ j (e w) z)).trans ?_
    rw [← mul_sum, e.sum_comp (fun y => walk P σ j y z), col_stoch sym row, mul_one]
  · refine (sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (cap j (e w) z) (walk_ge hp σ i x w)).trans ?_
    rw [← sum_mul, stoch row hi, one_mul]

theorem test (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V)
    (hx : x ≠ z) (hn : σ x ≠ z) (i g j : ℕ) :
    ∑ w, walk P σ i x w * (∑ v ∈ ({w,σ w} : Finset V),
      walk P σ g w v * walk P σ j v z) ≤ charge r i g j := by
  rw [charge]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    rw [sum_eq_single x]
    · simp [walk.eq_1, hx.symm, hn.symm]
    · intro y _ ne
      simp [walk.eq_1, ne.symm]
    · simp
  next =>
    let e : V ≃ V := ⟨σ,σ,hi,hi⟩
    have h := add_le_add (middle hp sym row hi cap x z i j (Equiv.refl V))
      (middle hp sym row hi cap x z i j e)
    have rg := (walk_ge hp σ g x z).trans (cap g x z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h rg)
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro w _
    change _ ≤ r g * (walk P σ i x w * walk P σ j w z + walk P σ i x w * walk P σ j (σ w) z)
    rw [← mul_add, mul_left_comm (r g)]
    apply mul_le_mul_of_nonneg_left _ (walk_ge hp _ _ _ _)
    rw [mul_add]
    by_cases he : w = σ w
    · rw [← he, insert_eq_of_mem (mem_singleton_self w), sum_singleton]
      exact (mul_le_mul_of_nonneg_right (cap _ _ _) (walk_ge hp _ _ _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg rg (walk_ge hp _ _ _ _)))
    rw [sum_pair he]
    exact add_le_add (mul_le_mul_of_nonneg_right (cap _ _ _) (walk_ge hp _ _ _ _))
      (mul_le_mul_of_nonneg_right (cap _ _ _) (walk_ge hp _ _ _ _))

theorem outer_bound (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V)
    (hx : x ≠ z) (hn : σ x ≠ z) (k i : ℕ) :
    ∑ w, walk P σ i x w * repeats P σ k w z ≤ budget r k i := by
  induction k generalizing i with
  | zero => simp [repeats,budget]
  | succ k ih =>
    simp only [repeats, mul_add, sum_add_distrib, visits_step, budget]
    apply add_le_add
    · simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, left_mul]
      exact ih _
    · simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      simp only [← mul_sum]
      exact test hp sym row hi cap x z hx hn _ _ _

end Switching

theorem budget_loss (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V)
    (hx : x ≠ z) (hn : σ x ≠ z) (k : ℕ) :
    walk P σ k x z ≤ bridge P σ k ∅ x z + budget r k 0 := by
  have h := Switching.outer_bound hp sym row hi cap x z hx hn k 0
  simp only [walk.eq_1, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true] at h
  simpa [visits] using (visit_bound hp σ k ∅ x z).trans
    (add_le_add (le_refl _) h)

end SpectralMatching
