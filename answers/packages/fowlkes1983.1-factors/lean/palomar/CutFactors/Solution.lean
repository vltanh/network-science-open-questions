module

public import CutFactors.Sharp

public section
open Finset
open CutFactors
open scoped Classical

namespace CutFactorsChallenge

theorem profile_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    score M ≤ profile N (row M) (col M) ∧
    profile N (row M) (col M) ≤ min (pairs (row M)) (pairs (col M)) := by
  exact CutFactors.profile_bound M N h

theorem split_score {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N)
    (hp : 0 < pairs (row M)) (hq : 0 < pairs (col M)) :
    factors (score M) (profile N (row M) (col M)) (pairs (row M)) (pairs (col M)) := by
  exact CutFactors.split_score M N h hp hq

theorem profile_step {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) :
    2 * profile N p q ≤ 3 * pair (p i) +
      2 * profile N (cut p i (p i)) (cut q j (p i)) := by
  exact CutFactors.profile_step N p q i j hi hij

theorem greedy_exists {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (ht : ∑ i, p i = ∑ j, q j) :
    ∃ M, Greedy p q M := by
  exact CutFactors.greedy_exists p q ht

theorem greedy_bound {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M) :
    row M = p ∧ col M = q ∧ 2 * profile N p q ≤ 3 * score M := by
  exact CutFactors.greedy_bound N h

theorem sharp :
    ∃ (M : Fin 2 → Fin 2 → ℕ), Greedy ![2,2] ![3,1] M ∧
      score M = 2 ∧ profile 4 ![2,2] ![3,1] = 3 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by
  exact CutFactors.sharp

end CutFactorsChallenge
