module

public import TraceOrders.Sampling

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

private theorem polynomialLimit (P : Polynomial ℝ) (w : ℝ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (h : Tendsto
        (fun t => P.eval (f t : ℝ)) atTop (𝓝 w)) : P = Polynomial.C w := by
  have hd : P.degree ≤ 0 := by
    by_contra! hn
    have ht := (Polynomial.abs_tendsto_atTop hn).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hf)
    exact not_tendsto_nhds_of_tendsto_atTop ht _ h.abs
  have hp := Polynomial.eq_C_of_degree_le_zero hd
  have hl : Tendsto (fun _ : ℕ => P.coeff 0) atTop (𝓝 w) := by
    refine h.congr fun t => ?_
    exact (congrArg (Polynomial.eval (f t : ℝ)) hp).trans Polynomial.eval_C
  have hw : P.coeff 0 = w := tendsto_nhds_unique tendsto_const_nhds hl
  exact hp.trans (congrArg Polynomial.C hw)

/-- Above the critical rate the sampled coefficient cannot have a polynomial approximant. See `thm:necessary`. -/
theorem necessary (r q i : ℕ) (s C w b : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hT : Taylor r T A C h) (hP : Fits r s T P)
    (hA : Tendsto (A i) atTop (𝓝 w)) (hd : Detects q (A i) w b) :
    P i = Polynomial.C w ∧ b^(2*r) * (q : ℝ)^(r-i) ≤ 1 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hlen : Tendsto (lengthAt r) atTop atTop := by
    have hr : 0 < r := by omega
    exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (show 0 < 2*r by omega))
      tendsto_id
  have hv : (1:ℝ) < (q:ℝ)^(r-i) := one_lt_pow₀ hq' (by omega)
  have hl := sampling r q i s C ((q:ℝ)^(r-i))⁻¹ h T A P hi hq hs
    (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hv) hT hP
  have hn : (q:ℝ)^(r-i) ≠ 0 := by linarith
  simp only [mul_inv_cancel₀ hn, one_pow, mul_one] at hl
  have hm := (hA.comp hlen).sub hl
  simp only [Function.comp_apply, sub_sub_cancel, sub_zero] at hm
  have hval := polynomialLimit (P i) w (lengthAt r) hlen hm
  refine ⟨hval, ?_⟩
  by_contra! hlarge
  have hdetect : 1 < (q:ℝ) * b^2 := by
    by_contra! hsmall
    have hu := pow_le_one₀ (n := r) (by positivity : 0 ≤ (q:ℝ) * b^2) hsmall
    rw [mul_pow, ← pow_mul, mul_comm] at hu
    have hnn : 0 ≤ b^(2*r) := by rw [pow_mul]; positivity
    exact hlarge.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq'.le (Nat.sub_le r i)) hnn).trans hu)
  obtain ⟨δ, hδ, hlo⟩ := hd hdetect
  let a := b^(2*r) * (q:ℝ)^(r-i)
  have ha : 0 < a := zero_lt_one.trans hlarge
  have hc := (sampling r q i s C a⁻¹ h T A P hi hq hs
    (inv_pos.mpr ha) (inv_lt_one_of_one_lt₀ hlarge) hT hP).abs
  rw [abs_zero] at hc
  apply hδ.not_ge
  refine ge_of_tendsto hc ?_
  filter_upwards [hlen.eventually hlo] with t ht
  unfold values
  rw [hval, Polynomial.eval_C, abs_mul,
      abs_of_pos (pow_pos (mul_pos (zero_lt_one.trans hv) (inv_pos.mpr ha)) t)]
  refine le_trans (b := δ * b^(lengthAt r t) * ((q:ℝ)^(r-i) * a⁻¹)^t) ?_
    (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [lengthAt, pow_mul _ (2*r) t, mul_assoc, ← mul_pow,
      ← mul_assoc (b^(2*r)), show b^(2*r) * (q:ℝ)^(r-i) = a from rfl,
      mul_inv_cancel₀ ha.ne', one_pow, mul_one]

end TraceOrders
