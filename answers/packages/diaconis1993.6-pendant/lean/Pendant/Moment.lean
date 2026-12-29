module

public import Pendant.Center

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- Control of the tagged second moment using arithmetic and harmonic degrees. See `thm:moment`. -/
theorem moment {V : Type} [Fintype V] (d g : V → ℝ) (n b s a c t u γ E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hγ : 0 < γ)
    (hr : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ t^2*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤ b*(t+u)^2*E := by
  have h₁ : s*γ*(∑ i, d i*(g i-a)^2) ≤ b*u^2*E := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = s*γ*(n*(∑ i, d i*(g i-a)^2)) := by ring
      _ ≤ s*γ*(b*(∑ i, (d i)⁻¹)*(∑ i, d i*(g i-c)^2)) :=
        mul_le_mul_of_nonneg_left (recenter d g n b a c hn hp hb hd hvol ha hc) (by positivity)
      _ = b*(s*(∑ i, (d i)⁻¹))*(γ*(∑ i, d i*(g i-c)^2)) := by ring
      _ ≤ _ := by rw [hr]; linarith only [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ b*(n*u^2))]
  have h₂ : s*γ*(n*b*a^2) ≤ b*t^2*E := by
    have hx : n*a^2 ≤ ∑ i, g i ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) g
      simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hn,ha] at h
      apply le_of_mul_le_mul_left _ hp
      linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b*(s*γ)),
      mul_le_mul_of_nonneg_left hL hb.le]
  have h₃ : t*u*(∑ i, d i*g i^2) ≤
      (t+u)*(t*(∑ i, d i*(g i-a)^2)+u*(n*b*a^2)) := by
    rw [← hvol,sum_mul,mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (hd i).le (sq_nonneg (t*(g i-a)-u*a))]
  apply le_of_mul_le_mul_left _ (mul_pos ht hu)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (t+u)*t),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (t+u)*u),
    mul_le_mul_of_nonneg_left h₃ (mul_pos hs hγ).le]

end Pendant
