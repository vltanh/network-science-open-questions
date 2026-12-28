module

public import ShuffleCriterion.Main

public section
open Finset
open ShuffleCriterion

namespace ShuffleCriterionChallenge

theorem propagation {G : Type} [Group G] [Fintype G] (T : ℕ)
    (F : Fin (T + 1) → G → ℝ) (A : Set G) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ g ∈ A, cost F g 1 ≤ C) (g : G) (z : ℤ) (k : ℕ) (hw : Word A g z k) :
    cost F g z ≤ (k : ℝ) ^ 2 * C := by
  exact ShuffleCriterion.propagation T F A C hC ha g z k hw

theorem variance {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ) :
    (∑ g, P.p g * ∑ x, (f (x * g⁻¹) - step P f x) ^ 2) =
      energy f - energy (step P f) := by
  exact ShuffleCriterion.variance P f

theorem cylinder {G : Type} [Group G] [Fintype G] (P : Law G) (f : G → ℝ)
    (T : ℕ) (hT : 0 < T) :
    (∑ g, P.p g * cost (track P f T) g 1) = 2 * energy f := by
  exact ShuffleCriterion.cylinder P f T hT

theorem contraction {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hr : Robust P η L) (f : G → ℝ) (hf : ∑ x, f x = 0) :
    energy (run P f T) ≤ energy f / 4 := by
  exact ShuffleCriterion.contraction P η L T he hT ht hr f hf

theorem mixing {G : Type} [Group G] [Fintype G] (P : Law G) (η : ℝ)
    (L T b : ℕ) (he : 0 < η) (hT : 0 < T) (ht : 8 * (L : ℝ) ^ 2 ≤ η * T)
    (hb : 16 * Fintype.card G ≤ 4 ^ b) (hr : Robust P η L) :
    tv (walk P (b * T)) ≤ 1 / 8 := by
  exact ShuffleCriterion.mixing P η L T b he hT ht hb hr

theorem necessary {G : Type} [Group G] [Fintype G] (P : Law G) (t : ℕ)
    (ht : 0 < t) (hm : tv (walk P t) ≤ 1 / 4) :
    Robust P (1 / (4 * (t : ℝ))) (2 * t) := by
  exact ShuffleCriterion.necessary P t ht hm

theorem cards (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Diameter A D ∧ Both A) :
    Robust P η (4 * n * D + 2) := by
  exact ShuffleCriterion.cards n P η D ha

theorem localSwap (n : ℕ) (P : Law (Deck n)) (η : ℝ) (D : ℕ)
    (ha : ∀ A : Set (Deck n), Large P η A → Spread A D) :
    Robust P η ((2 * D + 2) * n) := by
  exact ShuffleCriterion.localSwap n P η D ha

end ShuffleCriterionChallenge
