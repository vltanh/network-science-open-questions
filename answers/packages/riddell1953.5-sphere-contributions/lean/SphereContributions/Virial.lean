module

public import SphereContributions.Limit
public import SphereContributions.Survival

/-! Physical diameter, Mayer sign and all feasible sequences. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m : ℕ} {a : ℝ}

/-- The labelled Mayer integral with a minus sign per edge and the virial prefactor. -/
theorem virial_eq (hn : 2 ≤ n) (m : ℕ) (ha : 0 < a) :
    virial n m a = (-1:ℝ)^(m+1) * (V*a^3)^n * contribution n m := by
  have hs : (∑ H ∈ stars n m, (-1:ℝ)^#H * volume.real (region H a)) =
      (-1:ℝ)^m * a^(3*n) * ∑ H ∈ stars n m, integral H := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun H h => ?_
    have he : #H = m := (mem_powersetCard.mp (mem_filter.mp h).1).2
    rw [he, scale_integral H ha, mul_assoc]
  have hV : 0 < V := by unfold V; positivity
  rw [virial, ← stars_eq hn m, hs, contribution, factor, mul_pow, pow_succ, pow_mul]
  field_simp

/-- The relative equivalent holds with its physical sign for any sequence of
positive diameters and any feasible sequence of edge counts. -/
theorem virial_limit (m : ℕ → ℕ) (a : ℕ → ℝ)
    (hm : ∀ n, 2 ≤ n → n+1 ≤ m n ∧ m n ≤ (n+1).choose 2)
    (ha : ∀ n, 2 ≤ n → 0 < a n) :
    Filter.Tendsto (fun n => ((-1:ℝ)^(m n+1)*(V*(a n)^3)^n*meshSum n (m n) (spacing n)) /
      virial n (m n) (a n)) Filter.atTop (nhds 1) := by
  apply (relative_limit m hm).congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hp := ha n hn
  have hV : 0 < V := by unfold V; positivity
  rw [virial_eq hn _ hp, mul_div_mul_left _ _ (by positivity)]

end

end SphereContributions
