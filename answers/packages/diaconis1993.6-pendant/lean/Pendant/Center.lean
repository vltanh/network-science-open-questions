module

public import Pendant.Fiber

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- The ratio of arithmetic and harmonic degrees controls recentering at the uniform mean. See `lem:center`. -/
theorem recenter {V : Type} [Fintype V] (d g : V → ℝ) (n b a c : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0) :
    n * (∑ i, d i * (g i-a)^2) ≤ b * (∑ i, (d i)⁻¹) * ∑ i, d i * (g i-c)^2 := by
  have haux (i : V) : b^2*(d i)⁻¹-2*b+d i = (b-d i)^2/d i := by
    have := hd i
    field_simp
    ring
  have hsq := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => b*(g i-c)-d i*(g i-c))
    (f := fun i => b^2*(d i)⁻¹ - 2*b + d i)
    (g := fun i => d i * (g i-c)^2)
    (fun i _ => by rw [haux]; exact div_nonneg (sq_nonneg _) (hd i).le)
    (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    (fun i _ => by
      rw [haux,div_mul_eq_mul_div]
      apply le_of_eq
      apply (eq_div_iff (hd i).ne').2
      ring)
  rw [sum_sub_distrib,hc,← mul_sum,sum_sub_distrib,ha,sum_const,card_univ,
    nsmul_eq_mul,hn,sum_add_distrib,hvol,sum_sub_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,hn] at hsq
  have hy : ∑ i, d i*(g i-a)^2 =
      (∑ i, d i*(g i-c)^2) + (a-c)^2*(∑ i, d i) - 2*(a-c)*(∑ i, d i*(g i-c)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hy,hc,hvol]
  apply le_of_mul_le_mul_left _ (mul_pos hp hb)
  linarith only [mul_le_mul_of_nonneg_left hsq hp.le]

end Pendant
