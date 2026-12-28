module

public import TreeDegrees.Spectrum
public import TreeDegrees.Balancing

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

lemma dropConstant (F : ℝ[X]) (c : ℝ) (hc : 0 < c) (k : ℕ) :
    cdf (C c * F) k = cdf F k := by
  unfold cdf
  simp only [coeff_C_mul, ← mul_sum, eval_mul, eval_C]
  exact mul_div_mul_left _ _ hc.ne'

lemma dropRoot (F : ℝ[X]) (k : ℕ) :
    cdf (X * F) (k + 1) = cdf F k := by
  unfold cdf
  rw [sum_range_succ']
  simp only [coeff_X_mul_zero, coeff_X_mul, eval_mul, eval_X, one_mul, add_zero]

/-- A local degree budget gives a binomial stochastic lower bound. See `thm:dominance`. -/
theorem dominance (a b : ℕ) (G : Network a b) (d : ℝ)
    (ht : 0 < (trees G).eval 1) (hd : 0 ≤ d) (hsum : budget G ≤ a * d)
    (k : ℕ) : cdf (trees G) (k + 1) ≤ cdf (bin a d) k := by
  obtain ⟨c, μ, j, hc, hμ, hj, htrace, he⟩ := factors a b G ht
  have hj' := mem_univ j
  let S := (univ : Finset (Neighbors a)).erase j
  have hcard : S.card = a := by
    simp [S, card_erase_of_mem, Neighbors]
  have hsum' : ∑ i ∈ S, μ i ≤ S.card * d := by
    rw [hcard]
    have h := add_sum_erase univ μ hj'
    rw [hj, zero_add] at h
    exact (le_of_eq h).trans (htrace.trans hsum)
  rw [he, dropConstant _ c hc, ← mul_prod_erase univ (fun i => X + C (μ i)) hj',
    hj, map_zero, add_zero, dropRoot]
  simpa only [hcard] using smoothing a S μ d (fun i _ => hμ i) hd hsum' k

end TreeDegrees
