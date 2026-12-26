module

public import BalancedNets.Weights
import Mathlib.Tactic.Linarith

/-! The uniform line model and the expected fraction of distinct reachable vertices. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_full (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (uniform V).Full := by
  intro x
  simp [uniform, Fintype.card_pos]

theorem uniform_cap [Nonempty V] (U : Finset V) :
    cap (uniform V) U = (U.card : ℝ) / Fintype.card V := by
  simp only [cap, uniform, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, singleton_subset_iff, ← mul_sum]
  have h (x : V) : bit (x ∈ U) = if x ∈ U then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [h, sum_boole, filter_mem_eq_inter, univ_inter, div_eq_mul_inv, mul_comm]

private lemma chance_eq (p : Draw V) (S T : Finset V) (t : ℕ) (d : V → ℕ) :
    chance p S T t d =
      (∑ σ, ∑ g, mass p (assign σ d) g * bit (Hit g S T t)) / Fintype.card (Equiv.Perm V) := by
  classical
  have h (σ : Equiv.Perm V) :
      (∑ g, mass p (assign σ d) g * bit (Hit g S T t)) + loss p S T t (assign σ d) = 1 := by
    rw [loss, ← sum_add_distrib, ← mass_sum p (assign σ d)]
    apply sum_congr rfl
    intro g _
    by_cases hg : Hit g S T t <;> simp [hg, miss]
  have he := congrArg (fun f : Equiv.Perm V → ℝ => ∑ σ, f σ) (funext h)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  have hP : 0 < (Fintype.card (Equiv.Perm V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chance, eq_div_iff hP.ne', sub_mul, one_mul, div_mul_cancel₀ _ hP.ne']
  linarith

omit [DecidableEq V] in
private lemma card_reached (g : Net V) (S : Finset V) (t : ℕ) :
    ∑ x, bit (Hit g S {x} t) = ((reached g S t).card : ℝ) := by
  classical
  unfold reached bit
  rw [sum_boole]

/-- The average of singleton hit probabilities equals the expectation of the
actual reached fraction in the finite probability space. -/
theorem fraction_eq (p : Draw V) (S : Finset V) (t : ℕ) (d : V → ℕ) :
    fraction p S t d =
      (∑ σ, ∑ g, mass p (assign σ d) g * (reached g S t).card) /
        ((Fintype.card (Equiv.Perm V) : ℝ) * Fintype.card V) := by
  simp only [fraction, chance_eq, ← sum_div, div_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]
  simp only [← mul_sum, card_reached]

end BalancedNets
