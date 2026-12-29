module

public import HyperbolicIsing.Chains

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HyperbolicIsing

variable {V : Type}

/-- Sum the separator estimate over the targets, splitting the separator by distance. See `lem:shadow`. -/
theorem shadow {I J : Type} [Fintype I] [Fintype J]
    (t : J → ℝ) (a r : I → ℝ) (h : I → J → ℝ) (U : Finset I) (F M : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hcut : ∀ j, t j ≤ ∑ i, a i * h i j)
    (hn : ∀ i ∈ U, ∑ j, h i j ≤ r i * F)
    (hf : ∀ i ∉ U, ∑ j, h i j ≤ r i * M) :
    ∑ j, t j ≤ (∑ i ∈ U, a i * r i) * F + (∑ i ∈ Uᶜ, a i * r i) * M := by
  refine (sum_le_sum (fun j _ => hcut j)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_mul]
  rw [← sum_add_sum_compl U]
  apply add_le_add
  · refine sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn i hi) (ha i)
  · refine sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf i (mem_compl.mp hi)) (ha i)

/-- Close the shadow inequality at a summable polynomial rate. See `lem:descent`. -/
theorem descent (F : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (h₀ : F 0 ≤ K)
    (h : ∀ n > 0, F n ≤ F (n/4) / (2 * 4^6) + K / (2 * (n+1:ℝ)^6)) :
    ∀ n, F n ≤ K / (n+1:ℝ)^6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; simpa using h₀
    have hdiv : (n : ℝ)+1 ≤ 4 * ((↑(n/4:ℕ) : ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 4*(n/4+1) by omega)
    have hp := pow_le_pow_left₀ (by positivity) hdiv 6
    rw [mul_pow] at hp
    refine (h n (by omega)).trans ?_
    have h₁ := ih (n/4) (by omega)
    have h₂ : F (n/4) / (2 * 4^6) ≤ K / (2 * (n+1:ℝ)^6) := by
      apply (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (2*4^6:ℝ))).trans
      rw [div_div]
      apply div_le_div_of_nonneg_left hK (by positivity)
      linarith only [hp]
    linarith only [h₂, show K / (2 * (n+1:ℝ)^6) = (K / (n+1:ℝ)^6) / 2 by rw [div_div, mul_comm]]

end HyperbolicIsing
