module

public import SwapEnergy.Deficit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

/-- Normalization for discrete exclusion on regular graphs. See `cor:exclusion`. -/
theorem exclusion {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c r β : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) (hm : Mode f G d r β) :
    Fintype.card V * saving d c - (Fintype.card V * (d+1) - 2*r*d) * factor d ≤
      2*r*d*factor d*β := by
  have e : total G (energy f) = 2*r*d*(1-β) := by
    trans ∑ x, f x * (∑ w, ∑ i, G w i * diff f w i x)
    · simp only [total, row, energy, mul_sum]
      conv => rhs; rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    trans 2*r*d*(1-β) * (∑ x, f x ^ 2)
    · rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [hm]
      ring
    unfold UnitMass at hf
    rw [hf, mul_one]
  have h := deficit f G d c hf hd hc hg hb
  rw [e] at h
  linarith only [h]

end SwapEnergy
