module

public import UnlabelledBlocks.Order

/-! From local order estimates to the successive connectivity ratio at fixed size. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

open Filter Topology

variable {r : ℕ} {M L : ℕ → ℝ}

/-- A uniform relative error on the central window combines with the
normalized tail estimate to give a relative asymptotic for the total count. -/
theorem size_transfer (h : OrderEstimate r M L) :
    Tendsto (fun m => (sizeCount m r : ℝ) / (M m * Real.exp (-partialExp r (L m))))
      atTop (𝓝 1) := by
  obtain ⟨W, q, ε, hε, hq, ht, he⟩ := h
  have hz : Tendsto (fun m => ε m * ∑ v ∈ W m, q m v) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε.mul hq
  have hd : Tendsto (fun m => (∑ v ∈ W m, slice r M L m v) -
      ∑ v ∈ W m, q m v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [he] with m hm
    rw [Real.norm_eq_abs, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hm.2)
  have hc : Tendsto (fun m => ∑ v ∈ W m, slice r M L m v) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hq
  have ha := ht.add hc
  rw [zero_add] at ha
  refine Tendsto.congr' ?_ ha
  filter_upwards [he] with m hm
  rw [sum_sdiff hm.1, sizeCount, Nat.cast_sum]
  simp only [slice, div_eq_mul_inv, sum_mul]

/-- The factor between successive connectivity exponents. -/
theorem successive_exponents (r : ℕ) (x : ℝ) :
    Real.exp (-partialExp (r+1) x) =
      Real.exp (-partialExp r x) * Real.exp (-(x ^ r / r.factorial)) := by
  rw [partialExp, sum_range_succ, neg_add, Real.exp_add, partialExp]

/-- Conditional form of the sharp Walsh and Wright ratio. Both window
estimates use the same M and L. Their windows and error bounds may differ. -/
theorem order_ratio (hr : 0 < r) (hM : ∀ᶠ m in atTop, 0 < M m)
    (hL : Tendsto L atTop atTop) (h0 : OrderEstimate r M L)
    (h1 : OrderEstimate (r+1) M L) :
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r /
      Real.exp (-(L m ^ r / r.factorial))) atTop (𝓝 1) ∧
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r) atTop (𝓝 0) := by
  have hratio : Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r /
      Real.exp (-(L m ^ r / r.factorial))) atTop (𝓝 1) := by
    have hh := (size_transfer h1).div (size_transfer h0) (by norm_num)
    rw [div_one] at hh
    refine Tendsto.congr' ?_ hh
    filter_upwards [hM, (size_transfer h0).eventually_ne (by norm_num : (1 : ℝ) ≠ 0)]
      with m hm hn
    have hd : (sizeCount m r : ℝ) ≠ 0 := fun he => hn (by simp [he])
    rw [Pi.div_apply, successive_exponents]
    field_simp
  refine ⟨hratio, ?_⟩
  have hp : Tendsto (fun m => L m ^ r) atTop atTop :=
    (tendsto_pow_atTop hr.ne').comp hL
  have hdiv := hp.atTop_div_const (show (0 : ℝ) < r.factorial by positivity)
  have he : Tendsto (fun m => Real.exp (-(L m ^ r / r.factorial))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have ht := hratio.mul he
  rw [one_mul] at ht
  refine Tendsto.congr' ?_ ht
  exact Eventually.of_forall fun _ => div_mul_cancel₀ _ (Real.exp_pos _).ne'

end

end UnlabelledBlocks
