module

public import SparseColours.FixedCliqueDefs
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform polynomial bounds at positive sparse densities. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

theorem coefficient_mono (q : ℕ) [NeZero q] (u a : ℕ) {d b : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) :
    coefficient q u a d ≤ coefficient q u a b := by
  unfold coefficient
  apply sum_le_sum
  intro k _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hb _) (by positivity)) (by positivity)

/-- On any positive compact density interval, the smallest excess is the
power in a uniform estimate from above and below. -/
theorem power_bounds (law : FixedBudget) (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ)
    (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d*n ≤ m → 8*m ≤ n →
      c/(n:ℝ)^leastExcess q u ≤ failureProb (Fin n) q (u-1) m ∧
      failureProb (Fin n) q (u-1) m ≤ C/(n:ℝ)^leastExcess q u := by
  let a := leastExcess q u
  obtain ⟨B,_,h⟩ := law.asymptotic q hq u hu
  have h₁ : 0 < coefficient q u a d := law.positive q hq u hu hd
  have h₂ : 0 < coefficient q u a 1 := law.positive q hq u hu zero_lt_one
  let c := coefficient q u a d / 2
  have hc : 0 < c := half_pos h₁
  have ht := (tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const
    (lt_min hc zero_lt_one)
  refine ⟨c,coefficient q u a 1 + 1,hc,by positivity,?_⟩
  filter_upwards [h,ht,eventually_ge_atTop 1] with n hf hs hn
  intro m hd' hm
  have hn' : 0 < (n:ℝ) := by positivity
  have ha : 0 < (n:ℝ)^a := by positivity
  have he : |(n:ℝ)^a * failureProb (Fin n) q (u-1) m - coefficient q u a (m/(n:ℝ))|
      ≤ B/n := (hf m hm).1
  have hl := coefficient_mono q u a hd.le ((le_div_iff₀ hn').mpr hd')
  have hu' := coefficient_mono q u a (show 0 ≤ (m:ℝ)/n by positivity)
    ((div_le_one hn').mpr (by exact_mod_cast (show m ≤ n by omega)))
  have hs' := lt_min_iff.mp hs
  constructor
  · apply (div_le_iff₀ ha).mpr
    rw [mul_comm]
    unfold c at *
    linarith only [(abs_le.mp he).1,hl,hs'.1]
  · apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    linarith only [(abs_le.mp he).2,hu',hs'.2]

end SparseColours.Fixed
