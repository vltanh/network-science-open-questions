module

public import LastCycles.Presence

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} [DecidableEq A]

lemma linear_product (S : Finset A) (p q : A → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u)
    (h : (∀ u, p u ≤ q u) ∨ (∀ u, q u ≤ p u)) :
    ∏ u ∈ S, p u + ∑ u ∈ S, (q u-p u)*(∏ v ∈ S.erase u, p v) ≤ ∏ u ∈ S, q u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have h₁ : (q u-p u)*(∏ v ∈ S, p v) ≤ (q u-p u)*(∏ v ∈ S, q v) := by
      rcases h with h|h
      · exact mul_le_mul_of_nonneg_left (product_real S hp h) (sub_nonneg.mpr (h u))
      exact mul_le_mul_of_nonpos_left (product_real S hq h) (sub_nonpos.mpr (h u))
    have h₂ (v : A) (hv : v ∈ S) :
        (q v-p v) * (∏ w ∈ (insert u S).erase v, p w) =
          p u * ((q v-p v) * ∏ w ∈ S.erase v, p w) := by
      have hne : u ≠ v := fun he => hu (he ▸ hv)
      rw [erase_insert_of_ne hne,prod_insert (show u ∉ S.erase v from
        fun h => hu (mem_erase.mp h).2)]
      ring
    rw [sum_insert hu,prod_insert hu,prod_insert hu,erase_insert hu,
      sum_congr rfl h₂,← mul_sum]
    linarith only [h₁,mul_le_mul_of_nonneg_left ih (hp u)]

lemma poisson_order {i j : ℕ} (h : i ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    poisson i x ≤ poisson j x := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (poisson_mono (j+1) hx)

lemma poisson_one {j : ℕ} (hj : 0 < j) : poisson j 0 = 1 := by
  cases j with
  | zero => omega
  | succ j => simp [poisson,Finset.sum_range_succ']

end LastCycles
