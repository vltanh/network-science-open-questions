module

public import SpectralMatching.Spectral

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {σ : V → V} {β t ρ ε : ℝ}

/-- Total weight of visits to forbidden sites, counted with multiplicity. -/
noncomputable def visits (P : V → V → ℝ) (σ : V → V) (k : ℕ) (F : Finset V) (x z : V) :=
  ∑ i ∈ range (k+1), ∑ v ∈ F, walk P σ i x v * walk P σ (k-i) v z

/-- Total weight of pairs of visits to the same orbit. -/
noncomputable def repeats (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | k+1, x, z => ∑ y, P x (σ y) * (repeats P σ k y z + visits P σ k {x,σ x} y z)

namespace Switching

theorem walk_step (P : V → V → ℝ) (σ : V → V) (k : ℕ) (x z : V) :
    walk P σ (k+1) x z = ∑ y, P x (σ y) * walk P σ k y z := by
  cases k <;> simp [walk, unrestricted]

theorem walk_ge (hp : ∀ a b, 0 ≤ P a b) (σ : V → V) (k : ℕ) (x z : V) :
    0 ≤ walk P σ k x z := by
  induction k generalizing x with
  | zero => simp [walk]; split <;> simp
  | succ k ih =>
    rw [walk_step]
    exact sum_nonneg fun y _ => mul_nonneg (hp _ _) (ih _)

theorem stoch (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (k : ℕ) (x : V) :
    ∑ z, walk P σ k x z = 1 := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    simp_rw [walk_step]
    rw [sum_comm]
    simp_rw [← mul_sum, ih, mul_one]
    exact perm_row row hi _

theorem left_mul (P : V → V → ℝ) (σ : V → V) (k : ℕ) (x z : V) :
    ∑ y, walk P σ k x y * P y (σ z) = walk P σ (k+1) x z := by
  induction k generalizing x with
  | zero => simp [walk, unrestricted]
  | succ k ih =>
    simp_rw [walk_step P σ k x, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]
    exact (walk_step P σ (k+1) _ _).symm

theorem visits_step (P : V → V → ℝ) (σ : V → V) (k : ℕ) (F : Finset V) (x z : V) :
    ∑ y, P x (σ y) * visits P σ k F y z =
      ∑ i ∈ range (k+1), ∑ v ∈ F, walk P σ (i+1) x v * walk P σ (k-i) v z := by
  simp only [visits, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, ← walk_step]

theorem repeats_ge (hp : ∀ a b, 0 ≤ P a b) (σ : V → V) (k : ℕ) (x z : V) :
    0 ≤ repeats P σ k x z := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [repeats]
    exact sum_nonneg fun y _ => mul_nonneg (hp _ _) (add_nonneg (ih _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (walk_ge hp _ _ _ _) (walk_ge hp _ _ _ _)))

theorem visits_union (hp : ∀ a b, 0 ≤ P a b) (σ : V → V) (k : ℕ) (F G : Finset V) (x z : V) :
    visits P σ k (F ∪ G) x z ≤ visits P σ k F x z + visits P σ k G x z := by
  unfold visits
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_union_inter]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => mul_nonneg (walk_ge hp _ _ _ _) (walk_ge hp _ _ _ _)

end Switching

/-- A union bound that retains the unconstrained transitions on each side of a collision. -/
theorem visit_bound (hp : ∀ a b, 0 ≤ P a b) (σ : V → V) (k : ℕ)
    (F : Finset V) (x z : V) :
    walk P σ k x z ≤ bridge P σ k F x z + visits P σ k F x z + repeats P σ k x z := by
  induction k generalizing F x with
  | zero =>
    by_cases e : x = z
    · subst z
      by_cases h : x ∈ F <;> simp [h,walk,bridge,visits,repeats]
    · by_cases h : x ∈ F <;> simp [h,e,walk,bridge,visits,repeats]
  | succ k ih =>
    have step : visits P σ (k+1) F x z =
        (if x ∈ F then walk P σ (k+1) x z else 0) + ∑ y, P x (σ y) * visits P σ k F y z := by
      rw [Switching.visits_step, visits, sum_range_succ']
      simp [walk, add_comm]
    rw [step, bridge]
    by_cases h : x ∈ F
    · rw [ite_eq_left h, ite_eq_left h, zero_add]
      exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (hp _ _)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          mul_nonneg (Switching.walk_ge hp _ _ _ _) (Switching.walk_ge hp _ _ _ _)))).trans
            (le_add_of_nonneg_right (Switching.repeats_ge hp _ _ _ _))
    rw [ite_eq_right h, ite_eq_right h, zero_add, Switching.walk_step, repeats,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((ih (insert x (insert (σ x) F)) y).trans ?_) (hp _ _)
    have t := Switching.visits_union hp σ k F {x,σ x} y z
    rw [show F ∪ {x,σ x} = insert x (insert (σ x) F) by ext; simp] at t
    rw [add_assoc, add_assoc]
    exact (add_le_add le_rfl (add_le_add t le_rfl)).trans (by rw [add_assoc, add_comm (visits _ _ _ {x,σ x} _ _)])

end SpectralMatching
