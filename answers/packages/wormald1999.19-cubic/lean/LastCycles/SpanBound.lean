module

public import LastCycles.BinCost

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

def spanConstant (l : ℕ) : ℝ := (20:ℝ)^(2*l)*(2*l).factorial*exp (1/20)

lemma spanConstant_pos (l : ℕ) : 0 < spanConstant l := by unfold spanConstant; positivity

lemma exp_three_quarters (g : ℕ) :
    exp (-(3/4*(g:ℝ))) ≤ (1/2:ℝ)^g := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (3:ℝ)/4 by norm_num) 3
  have hp : exp (-(3/4)) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at he
    linarith
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hp g
  rwa [← Real.exp_natCast_mul,show (g:ℝ)*(-(3/4)) = -(3/4*(g:ℝ)) by ring] at h

lemma geometric_span (l g : ℕ) :
    ((g:ℝ)+1)^l * spanCost l g ≤ spanConstant l * (1/2)^g := by
  have h₁ : (1+(g:ℝ))^(2*l) ≤ 20^(2*l) * (2*l).factorial *
      exp ((1+(g:ℝ))/20) := by
    have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ (1+(g:ℝ))/20 by positivity) (2*l)
    rw [div_pow,div_div,div_le_iff₀ (by positivity)] at h
    linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(4/5*(g:ℝ)))).le
  rw [mul_assoc,← Real.exp_add,show (1+(g:ℝ))/20+-(4/5*(g:ℝ)) =
    1/20+-(3/4*(g:ℝ)) by ring,Real.exp_add,← mul_assoc] at h₂
  rw [spanCost,add_comm (g:ℝ),← mul_assoc,← pow_add,← two_mul]
  exact h₂.trans (mul_le_mul_of_nonneg_left (exp_three_quarters g) (by positivity))

lemma fixed_peak (hd : 1 ≤ d) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (m M : ℕ) (A : Finset (Bins l y)) (hA : ∀ z ∈ A, peak z = M) :
    ∑ z ∈ A, binCost d m n z ≤ peakCost d m I y M^l * (2*spanConstant l) := by
  let B := A.image binVariation
  have h (z) (hz : z ∈ A) : binVariation z ∈ B := mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to h (binCost d m n)]
  have h₁ (g : ℕ) (_ : g ∈ B) :
      ∑ z ∈ A with binVariation z = g, binCost d m n z ≤
        peakCost d m I y M^l * (spanConstant l * (1/2)^g) := by
    let F := A.filter fun z => binVariation z = g
    have hh (z) (hz : z ∈ F) : peak z = M ∧ binVariation z = g :=
      ⟨hA z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have hm (z) (hz : z ∈ F) :
        binCost d m n z ≤ peakCost d m I y M^l * spanCost l g := by
      simpa only [(hh z hz).1,(hh z hz).2] using bin_bound hd hn hy m z
    refine (sum_le_card_nsmul F _ _ hm).trans ?_
    rw [nsmul_eq_mul,mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right ?_
      (spanCost_nonneg l g)) (geometric_span l g)) (pow_nonneg (peakCost_nonneg _ _ _ _ _) _)
    exact_mod_cast bin_multiplicity F hh
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (dyadic_sum B) (spanConstant_pos _).le)
    (pow_nonneg (peakCost_nonneg _ _ _ _ _) _)

end LastCycles
