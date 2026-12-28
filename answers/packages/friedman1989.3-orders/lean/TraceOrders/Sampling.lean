module

public import TraceOrders.Separation

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

private theorem sampledLimit (r h : ℕ) (E z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Tendsto (fun t => E * (lengthAt r t : ℝ)^h * z^t) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one h hz.le hz').const_mul
    (E * ((2 : ℝ) * r)^h)
  rw [mul_zero] at ht
  refine ht.congr fun t => ?_
  simp only [lengthAt, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  ring

private theorem sampledRatio (r q a t : ℕ) (s : ℝ)
    (hq : 1 < q) (hs : s^2 = (q : ℝ)) :
    (sizeAt q a t : ℝ)^r / s^(lengthAt r t) = (a : ℝ)^r := by
  have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [sizeAt, Nat.cast_mul, Nat.cast_pow, mul_pow, lengthAt, Nat.mul_assoc,
    pow_mul, hs, pow_mul', mul_div_cancel_right₀ _ (by positivity)]

/-- At the balancing sizes the aggregate estimate detects each exponential rate. See `lem:sampling`. -/
theorem sampling (r q i : ℕ) (s C z : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hz : 0 < z) (hz' : z < 1) (hT : Taylor r T A C h) (hP : Fits r s T P) :
    Tendsto (fun t : ℕ => (A i (lengthAt r t) - values P i (lengthAt r t)) *
      ((q : ℝ)^(r-i) * z)^t) atTop (𝓝 0) := by
  let X := fun j t => (A j (lengthAt r t) - values P j (lengthAt r t)) *
    ((q : ℝ)^(r-j) * z)^t
  refine separation r (range r) i (mem_range.mpr hi)
    (fun j hj => (mem_range.mp hj).le) X ?_
  obtain ⟨D, H, _, hD⟩ := hP
  intro a ha
  have hr : 0 < r := by omega
  have hq' : 0 < q := by omega
  have hF := (sampledLimit r h C z hz hz').add
    (sampledLimit r H (D*(1+(a:ℝ)^r)) z hz hz')
  rw [add_zero] at hF
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hF
  filter_upwards [eventually_gt_atTop 0] with t ht
  let n := sizeAt q a t
  let k := lengthAt r t
  have hn : 0 < n := by unfold n sizeAt; positivity
  have hk : 0 < k := by unfold k lengthAt; positivity
  have hid : ∑ j ∈ range r, X j t * (a:ℝ)^(r-j) =
      (scaled r A n k - scaled r (values P) n k) * z^t := by
    unfold scaled
    rw [← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    change (A j k - values P j k) * ((q : ℝ)^(r-j) * z)^t * _ = _
    unfold n sizeAt
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (r-j), pow_mul]
    ring
  rw [sub_zero, Real.norm_eq_abs, hid, abs_mul, abs_of_pos (pow_pos hz t)]
  have ht' := hT n k hn hk
  rw [abs_sub_comm] at ht'
  have hd := hD n k hn hk
  rw [sampledRatio r q a t s hq hs] at hd
  refine (mul_le_mul_of_nonneg_right ((abs_sub_le _ (T n k) _).trans
    (add_le_add ht' hd)) (pow_pos hz t).le).trans_eq ?_
  unfold k
  ring

end TraceOrders
