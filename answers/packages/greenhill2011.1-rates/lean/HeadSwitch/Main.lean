module

public import HeadSwitch.Projection
public import HeadSwitch.Pairs
public import HeadSwitch.Discount
public import HeadSwitch.Matrix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HeadSwitch

/-- One-step likelihood second moment for rejected proposals, `lem:rejection`. -/
theorem rejection (α ρ C : ℝ) (ha : 0 ≤ α)
    (hr : 0 < ρ) (hs : ρ ≤ 1/2) (hc : α ≤ C*ρ) :
    (1-α)/(1-ρ) + α^2/ρ ≤ 1 + (2+C^2)*ρ := by
  have ps : 0 < 1-ρ := by linarith
  have h1 : (1-α)/(1-ρ) ≤ 1+2*ρ := by
    apply (div_le_iff₀ ps).mpr
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs)]
  have h2 : α^2/ρ ≤ C^2*ρ := by
    apply (div_le_iff₀ hr).mpr
    have t := pow_le_pow_left₀ ha hc 2
    nlinarith only [t]
  linarith

/-- Propagation of the likelihood second moment, `lem:likelihood`. -/
theorem likelihood {I J : Type} [Fintype I] [Fintype J]
    (p x : I → ℝ) (q z : J → ℝ) (Q R : I → J → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hq : ∀ j, ∑ i, p i*Q i j = q j)
    (hz : ∀ j, ∑ i, p i*Q i j*(x i*R i j) = q j*z j)
    (hb : ∀ i, ∑ j, Q i j*(R i j)^2 ≤ B) :
    ∑ j, q j*(z j)^2 ≤ B * ∑ i, p i*(x i)^2 := by
  have one (j) : q j*(z j)^2 ≤ ∑ i, p i*Q i j*(x i*R i j)^2 := by
    have t (i) : 2*(p i*Q i j*(x i*R i j))*z j - p i*Q i j*(z j)^2 ≤
        p i*Q i j*(x i*R i j)^2 := by
      nlinarith only [mul_nonneg (mul_nonneg (hp i) (hQ i j))
        (sq_nonneg (x i*R i j - z j))]
    have e := sum_le_sum (s := univ) fun i _ => t i
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_mul, hz, hq] at e
    linarith
  apply (sum_le_sum (s := univ) fun j _ => one j).trans
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have t (j) : p i*Q i j*(x i*R i j)^2 = Q i j*(R i j)^2 * (p i*(x i)^2) := by ring
  simp only [t, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hb i) (mul_nonneg (hp i) (sq_nonneg _))

end HeadSwitch
