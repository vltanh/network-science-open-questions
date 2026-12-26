module

public import BalancedNets.Resampling
import Mathlib.Tactic.Linarith

/-! Pair all label assignments by exchanging the two labels of interest. -/

public section

namespace BalancedNets

open Finset Function

variable {V : Type*} [DecidableEq V]

private lemma assign_put (σ : Equiv.Perm V) (d : V → ℕ) (i j : V) (a b : ℕ) :
    assign σ (put d i j a b) = put (assign σ d) (σ i) (σ j) a b := by
  funext x
  obtain ⟨z, rfl⟩ := σ.surjective x
  simp [assign, put, update_apply]

private lemma relabel (σ : Equiv.Perm V) (d : V → ℕ) {i j : V} (hij : i ≠ j) (a b : ℕ) :
    assign (σ * Equiv.swap i j) (put d i j a b) = assign σ (put d i j b a) := by
  funext x
  obtain ⟨z, rfl⟩ := σ.surjective x
  have he : (σ * Equiv.swap i j).symm (σ z) = Equiv.swap i j z := by
    apply (σ * Equiv.swap i j).injective
    simp
  unfold assign
  rw [he, Equiv.symm_apply_apply]
  by_cases hz : z = i
  · subst z
    simp [put, hij]
  by_cases hz' : z = j
  · subst z
    simp [put, hij]
  simp [Equiv.swap_apply_of_ne_of_ne hz hz', put, hz, hz']

lemma choose_places {i j u v : V} (hij : i ≠ j) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm V, σ i = u ∧ σ j = v := by
  let τ := Equiv.swap i u
  have h : τ i = u := Equiv.swap_apply_left _ _
  have h' : u ≠ τ j := by
    rw [← h]
    exact τ.injective.ne hij
  refine ⟨Equiv.swap (τ j) v * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h, Equiv.swap_apply_of_ne_of_ne h' huv]
  · exact Equiv.swap_apply_left _ _

variable [Fintype V] (p : Draw V)

private lemma sum_swap (S T : Finset V) (t : ℕ) (d : V → ℕ) {i j : V}
    (hij : i ≠ j) (a b : ℕ) :
    ∑ σ, loss p S T t (assign σ (put d i j b a)) =
      ∑ σ, loss p S T t (assign σ (put d i j a b)) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro σ
  exact congrArg (loss p S T t) (relabel σ d hij a b).symm

lemma chance_swap (S T : Finset V) (t : ℕ) (d : V → ℕ) {i j : V}
    (hij : i ≠ j) (a b : ℕ) :
    chance p S T t (put d i j b a) = chance p S T t (put d i j a b) := by
  rw [chance, chance, sum_swap p S T t d hij a b]

lemma sum_difference (S T : Finset V) (t : ℕ) (d : V → ℕ) {i j : V}
    (hij : i ≠ j) (a b : ℕ) :
    ∑ σ, difference p S T t (assign σ d) (σ i) (σ j) a b =
      2 * ((∑ σ, loss p S T t (assign σ (put d i j (a + 1) b))) -
           (∑ σ, loss p S T t (assign σ (put d i j a (b + 1))))) := by
  simp only [difference, ← assign_put, sum_sub_distrib, sum_add_distrib]
  rw [sum_swap p S T t d hij (a + 1) b, sum_swap p S T t d hij a (b + 1)]
  ring

/-- One transfer toward equal degrees cannot reduce the hit probability. -/
theorem hit_transfer (S T : Finset V) (t : ℕ)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    chance p S T t (put d i j (a + 1) b) ≤
      chance p S T t (put d i j a (b + 1)) := by
  have he : 0 ≤ ∑ σ, difference p S T t (assign σ d) (σ i) (σ j) a b :=
    sum_nonneg fun σ _ => difference_nonneg p S T t _ (σ.injective.ne hij) hab
  rw [sum_difference p S T t d hij] at he
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

end BalancedNets
