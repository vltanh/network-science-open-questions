module

public import MayerRatios.BarrierRemoval
public import MayerRatios.BarrierReflect

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate
namespace Removal

variable {F : ℂ → ℂ} {r H δ L : ℝ} {z : ℂ} (R : Removal F r H)

def loss (z : ℂ) := ∑ i, Real.log ‖1+R.w i*z‖

lemma log_product (hn : F z ≠ 0) :
    Real.log ‖F z‖ = Real.log ‖R.G z‖ + R.loss z := by
  rw [R.eqn] at hn ⊢
  have hh := mul_ne_zero_iff.mp hn
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hh.1) (norm_ne_zero_iff.mpr hh.2),
    norm_prod,Real.log_prod]
  · rfl
  exact fun i hi => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mp hh.2 i hi)

lemma loss_upper (hd : 0 < δ) (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0)
    (hz : ‖z‖ < r) (hn : F z ≠ 0) :
    R.loss z ≤ (R.k:ℝ) * Real.log (1+δ⁻¹*r) := by
  rw [R.eqn] at hn
  have he := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
  unfold loss
  conv_rhs => rw [← Fintype.card_fin R.k,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => Real.log_le_log (norm_pos_iff.mpr (he i hi)) ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul (R.near hd h0 i) hz.le (norm_nonneg _) (by positivity))

lemma loss_lower (hd : 0 < δ) (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0)
    (hz : ‖z‖ < δ / 2) : (R.k:ℝ) * Real.log (1/2) ≤ R.loss z := by
  unfold loss
  conv_lhs => rw [← Fintype.card_fin R.k,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => Real.log_le_log (by norm_num) ?_
  have hb := mul_le_mul (R.near hd h0 i) hz.le (norm_nonneg _) (by positivity)
  have hm := norm_sub_norm_le (1:ℂ) (-(R.w i*z))
  rw [sub_neg_eq_add,norm_one,norm_neg,norm_mul] at hm
  rw [show δ⁻¹ * (δ / 2) = 1/2 by field_simp] at hb
  linarith only [hb,hm]

lemma compare (hL : 0 < L) (hc : ∀ w, ‖F (conj w)‖ = ‖F w‖)
    (hn : F z ≠ 0) :
    Real.log ‖F z‖ / L - symmetricLog R.G L z =
      (R.loss z + R.loss (conj z)) / (2*L) := by
  have hn' : F (conj z) ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact norm_ne_zero_iff.mpr hn)
  have ht := R.log_product hn'
  rw [hc] at ht
  unfold symmetricLog
  field_simp
  linarith only [ht,R.log_product hn]

lemma lower_log (hL : 0 < L) (hc : ∀ w, ‖F (conj w)‖ = ‖F w‖)
    (hd : 0 < δ) (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0) (hz : ‖z‖ < r) (hn : F z ≠ 0) :
    Real.log ‖F z‖ / L - (R.k/L) * Real.log (1+δ⁻¹*r) ≤ symmetricLog R.G L z := by
  rw [sub_le_comm, R.compare hL hc hn]
  have hn' : F (conj z) ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact norm_ne_zero_iff.mpr hn)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hL]
  have he := add_le_add (R.loss_upper hd h0 hz hn)
    (R.loss_upper hd h0 (by simpa using hz) hn')
  linarith only [mul_le_mul_of_nonneg_right he hL.le]

lemma upper_log (hL : 0 < L) (hc : ∀ w, ‖F (conj w)‖ = ‖F w‖)
    (hd : 0 < δ) (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0) (hz : ‖z‖ < δ/2) :
    symmetricLog R.G L z ≤ Real.log ‖F z‖ / L - (R.k/L) * Real.log (1/2) := by
  rw [le_sub_comm, R.compare hL hc (h0 z (hz.trans (half_lt_self hd)))]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hL (by positivity)]
  have he := add_le_add (R.loss_lower hd h0 hz)
    (R.loss_lower hd h0 (z := conj z) (by simpa using hz))
  linarith only [mul_le_mul_of_nonneg_right he hL.le]

end Removal

end
end MayerRatios.Barrier
