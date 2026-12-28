module

public import ReplicaBalance.Entropy

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open Real

variable {m : ℕ}

lemma centered (H : Spin (2*m) → ℝ) (s : Spin (2*m)) :
    ∑ p : Spin (2*m) × Spin (2*m),
      channel p.1 p.2 * (H (gauge s (gauge p.1 p.2)) - smooth H s) = 0 := by
  have h : (∑ x, ∑ y, channel x y * H (gauge s (gauge x y))) =
      smooth H s * (2 : ℝ)^(2*m) := by
    unfold smooth avg
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [Fintype.sum_prod_type]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, row_sum,
    one_mul, sum_const, card_univ, card_spin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h, mul_comm, sub_self]

def correction (H : Spin (2*m) → ℝ) (θ : Spin (2*m)) : ℝ :=
  ∑ p : Spin (2*m) × Spin (2*m),
    central m * channel p.1 p.2 * exp (smooth H (gauge θ p.1)) *
      (H (gauge θ p.2) - smooth H (gauge θ p.1))

lemma cancellation (H : Spin (2*m) → ℝ) : ∑ θ, correction H θ = 0 := by
  calc
    _ = ∑ s, central m * exp (smooth H s) *
        ∑ p : Spin (2*m) × Spin (2*m), channel p.1 p.2 *
          (H (gauge s (gauge p.1 p.2)) - smooth H s) := by
      unfold correction
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
        (f := fun s (p : Spin (2*m) × Spin (2*m)) =>
          central m * exp (smooth H s) * (channel p.1 p.2 *
            (H (gauge s (gauge p.1 p.2)) - smooth H s)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Fintype.sum_equiv (spinEquiv p.1) _ _ fun θ => ?_
      change _ = central m * exp (smooth H (gauge p.1 θ)) * (channel p.1 p.2 *
        (H (gauge (gauge p.1 θ) (gauge p.1 p.2)) - smooth H (gauge p.1 θ)))
      rw [gauge_comm p.1 θ, gauge_assoc, gauge_twice]
      ring
    _ = 0 := by simp only [centered, mul_zero, Finset.sum_const_zero]

/-- The logarithmic partition sum averaged over sign gauges lies between exact bounds. See `thm:gauge`. -/
theorem gauge_bound {m : ℕ} (H : Spin (2*m) → ℝ) :
    Real.log (central m * partition (smooth H)) ≤
      avg (fun θ => Real.log (sectionSum H θ)) ∧
    avg (fun θ => Real.log (sectionSum H θ)) ≤
      Real.log (central m * partition H) := by
  constructor
  · have ha := mul_pos (central_pos m) (partition_pos (smooth H))
    have h (θ : Spin (2*m)) : correction H θ ≤
        central m * partition (smooth H) *
          (log (sectionSum H θ) - log (central m * partition (smooth H))) :=
      entropy_tangent
        (fun p : Spin (2*m) × Spin (2*m) => central m * channel p.1 p.2)
        (fun p => smooth H (gauge θ p.1)) (fun p => H (gauge θ p.2))
        (fun p => mul_nonneg (central_pos m).le (channel_nonneg _ _))
        ha (section_pos H θ) (tilt_sum (smooth H) θ) (target_sum H θ)
    have hsum := Finset.sum_le_sum (s := univ) fun θ _ => h θ
    rw [cancellation, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_const, card_univ, card_spin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hh := nonneg_of_mul_nonneg_right hsum ha
    rw [avg, le_div_iff₀ (by positivity), mul_comm]
    exact sub_nonneg.mp hh
  · have h := log_average (sectionSum H) (section_pos H)
    rw [section_avg] at h
    exact h

end ReplicaBalance
