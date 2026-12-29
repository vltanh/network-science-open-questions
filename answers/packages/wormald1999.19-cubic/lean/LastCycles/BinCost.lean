module

public import LastCycles.PoissonPrice

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

def unitPrice (d m : ℕ) := multiplier d m * ((d:ℝ) * polyCost d)

def term (d m n : ℕ) (z : Bins l y) (u : Fin l) :=
  n * ticket d m n y (z u).val 0 * poisson (d-1) (high z u)

def binCost (d m n : ℕ) (z : Bins l y) :=
  ∏ u, term d m n z u

def peakCost (d m I y M : ℕ) :=
  unitPrice d m * lateFactor I y M / (1+(M:ℝ))

def spanCost (l g : ℕ) : ℝ :=
  (1+(g:ℝ))^l * exp (-(4/5*(g:ℝ)))

lemma unitPrice_nonneg (d m : ℕ) : 0 ≤ unitPrice d m := by
  have h := multiplier_pos d m
  unfold unitPrice polyCost
  positivity

lemma term_nonneg (d m n : ℕ) (z : Bins l y) (u : Fin l) : 0 ≤ term d m n z u :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ticket_nonneg _ _ _ _ _ _))
    (poisson_nonneg _ (Nat.cast_nonneg _))

lemma binCost_nonneg (d m n : ℕ) (z : Bins l y) : 0 ≤ binCost d m n z :=
  prod_nonneg fun _ _ => term_nonneg _ _ _ _ _

lemma peakCost_nonneg (d m I y M : ℕ) : 0 ≤ peakCost d m I y M :=
  div_nonneg (mul_nonneg (unitPrice_nonneg _ _) (lateFactor_pos _ _ _).le) (by positivity)

lemma spanCost_nonneg (l g : ℕ) : 0 ≤ spanCost l g := by unfold spanCost; positivity

lemma term_bound (hd : 1 ≤ d) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (m : ℕ) (z : Bins l y) (u : Fin l) :
    term d m n z u ≤ (peakCost d m I y (peak z) * (1+binVariation z)) *
      exp (-(4/5*(lengthUp z u:ℝ))) := by
  have he := le_high z u
  have ht := ticket_bound hd hn hy m (le_peak z u) (peak_le z)
  have hp := poisson_decay hd (Nat.cast_nonneg (z u).val) (Nat.cast_le.mpr he)
  have hm := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Nat.cast_nonneg n) (ticket_nonneg d m n y (z u).val 0))
  have hu := mul_le_mul_of_nonneg_left ht (show
    0 ≤ ((d:ℝ)*polyCost d)*exp (-(4/5*((high z u:ℝ)-(z u).val))) by
    unfold polyCost; positivity)
  have hdif : (lengthUp z u:ℝ) = (high z u:ℝ)-(z u).val := Nat.cast_sub he
  have h₁ : term d m n z u * (1+(high z u:ℝ)) ≤
      unitPrice d m * lateFactor I y (peak z) * exp (-(4/5*(lengthUp z u:ℝ))) := by
    rw [term,unitPrice,hdif]
    linarith only [hm,hu]
  have h₂ : (1+(peak z:ℝ)) ≤ (1+(high z u:ℝ)) * (1+(binVariation z:ℝ)) := by
    have ha : (peak z:ℝ) ≤ (high z u:ℝ)+binVariation z :=
      by exact_mod_cast (peak_variation z u).trans (Nat.add_le_add_right he _)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (high z u * binVariation z)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (term_nonneg d m n z u)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+(binVariation z:ℝ) by positivity)
  rw [peakCost,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₃,h₄]

lemma bin_bound (hd : 1 ≤ d) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (m : ℕ) (z : Bins l y) :
    binCost d m n z ≤ peakCost d m I y (peak z)^l * spanCost l (binVariation z) := by
  have h := product_real univ (term_nonneg d m n z) (term_bound hd hn hy m z)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow,← Real.exp_sum,
    sum_neg_distrib,← mul_sum,← Nat.cast_sum] at h
  simpa only [binCost,spanCost,binVariation,mul_assoc] using h

end LastCycles
