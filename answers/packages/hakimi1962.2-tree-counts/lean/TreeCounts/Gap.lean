module

public import TreeCounts.Super

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {I : Type*} [Fintype I]

noncomputable def triple (a b c : ℝ) : ℝ := ((2:ℕ)*(a*b+a*c+b*c)-a^2-b^2-c^2)/(4:ℕ)

noncomputable def penalty (k : ℕ) : ℝ :=
  triple (if 0 < k then (2:ℕ) else 1) (if 1 < k then (2:ℕ) else 1) (if 2 < k then (2:ℕ) else 1)

theorem triple_weight (x y z : ℝ) :
    triple (x+y) (x+z) (y+z) = x*y+x*z+y*z := by
  unfold triple
  push_cast
  ring

theorem triple_gap {j : I → ℕ} (hj : ∀ i, j i ≤ 3)
    (ht : ∑ i, j i = Fintype.card I) (hf : ∃ i, j i ≠ 1) :
    (21:ℝ)/16 ≤ ∏ i, penalty (j i) := by
  obtain ⟨i,hi⟩ : ∃ i, 2 ≤ j i := by
    by_contra! h
    obtain ⟨a,ha⟩ := hf
    have hl := sum_lt_sum (f := j) (s := univ) (g := fun _ => 1)
      (fun i _ => by have := h i; omega) ⟨a,mem_univ _,by have := h a; omega⟩
    simp [ht] at hl
  let l : I → ℝ := fun k => 3/4*(4/3)^j k
  have ht' : ∏ k, l k = 1 := by
    unfold l
    rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,ht,← mul_pow]
    norm_num
  have hp (k : I) : 0 ≤ l k := by unfold l; positivity
  have hl (k : I) : l k ≤ penalty (j k) := by
    unfold l
    have hm := hj k
    generalize j k = n at *
    interval_cases n <;> norm_num [penalty,triple]
  have hu : 21/16*l i ≤ penalty (j i) := by
    unfold l
    have hm := hj i
    generalize j i = n at *
    interval_cases n <;> norm_num [penalty,triple]
  calc
    (21:ℝ)/16 = 21/16 * ∏ k, l k := by rw [ht',mul_one]
    _ ≤ _ := by
      rw [← mul_prod_erase univ l (mem_univ i),← mul_assoc,
        ← mul_prod_erase univ (fun k => penalty (j k)) (mem_univ i)]
      exact mul_le_mul hu (prod_le_prod₀ (fun k _ => hp k) (fun k _ => hl k))
        (prod_nonneg (fun k _ => hp k)) ((hp i).trans (hl i))

end TreeCounts
