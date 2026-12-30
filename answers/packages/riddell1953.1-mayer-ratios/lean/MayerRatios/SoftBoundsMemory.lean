module

public import MayerRatios.SoftBoundsGaps

@[expose] public section

namespace MayerRatios.Soft.Bounds

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {M q : ℝ}

lemma initial_cost {E k : ℝ} (hE : 1 ≤ E) (hq : 0 < q) (hu : q ≤ 1)
    (hk : k ≤ q^2/(12*E)^2) : E*k ≤ q := by
  have he := zero_lt_one.trans_le hE
  calc
    _ ≤ E * (q^2/(12*E)^2) := mul_le_mul_of_nonneg_left hk he.le
    _ = q^2/(144*E) := by
      field_simp
      ring
    _ ≤ q^2 := div_le_self (sq_nonneg _) (by linarith only [hE])
    _ ≤ q := by simpa [sq] using mul_le_of_le_one_right hq.le hu

lemma short_cost {E k : ℝ} (n : ℕ) (he : 0 < E) (hq : 0 < q)
    (hk : k ≤ q^2/(12*E)^2) :
    (E * (12*E*q^n + 12*E*q^n))*k ≤ q^(n+2)/2 := by
  calc
    _ ≤ (E * (12*E*q^n + 12*E*q^n))*(q^2/(12*E)^2) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = q^(n+2)/6 := by
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := by linarith only [pow_pos hq (n+2)]

lemma combine_cost {E : ℝ} (n : ℕ) (he : 1 ≤ E) (hq : 0 < q) (hu : q ≤ 1) :
    q^(n+2)/2 + E*q^(n+1)*6 ≤ 12*E*q^(n+1) := by
  have h₁ : q^(n+2) ≤ q^(n+1) := by
    rw [pow_succ q (n+1)]
    exact mul_le_of_le_one_right (by positivity) hu
  have h₂ := le_mul_of_one_le_left (pow_pos hq (n+1)).le he
  linarith only [h₁,h₂,pow_pos hq (n+1)]

end
end MayerRatios.Soft.Bounds
