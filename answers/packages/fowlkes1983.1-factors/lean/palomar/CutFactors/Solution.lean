module

public import CutFactors.Envelope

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

theorem weight_add (t x y : ℕ) :
    0 ≤ weight t x ∧ weight t x + weight t y ≤ weight t (x + y) := by
  exact CutFactors.weight_add t x y

theorem weight_total (x N : ℕ) (h : x - 1 ≤ N) :
    ∑ t ∈ range N, weight t x = 3 * (pair x : ℤ) := by
  exact CutFactors.weight_total x N h

theorem envelope_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    3 * (score M : ℤ) ≤ envelope N (row M) (col M) := by
  exact CutFactors.envelope_bound M N h

theorem height_loss (a d : ℕ) :
    height a (a+d) - height a d ≤ 4 * (pair a : ℤ) := by
  exact CutFactors.height_loss a d

theorem greedy_envelope {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M)
    (hp : ∀ i, p i ≤ N) : envelope N p q ≤ 4 * (score M : ℤ) := by
  exact CutFactors.greedy_envelope N h hp

theorem envelope_sharp :
    envelope 4 ![2,2] ![3,1] = 8 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by
  exact CutFactors.envelope_sharp

end CutFactorsChallenge
