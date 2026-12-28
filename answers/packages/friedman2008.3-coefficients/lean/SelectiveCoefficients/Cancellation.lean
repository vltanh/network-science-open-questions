module

public import SelectiveCoefficients.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveCoefficients

open Filter
open scoped Topology

private theorem positiveLimit (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ)
    (hw : weights w) (h : Tendsto (average w P) atTop (𝓝 0))
    (hp : Tendsto P.eval atTop atTop) : False := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hp.eventually_gt_atTop (1:ℝ))
  have hn : ∀ᶠ k : ℕ in atTop, M ≤ (k:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop M)
  obtain ⟨k,hk,ht⟩ := (hn.and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  apply (not_le.mpr ht)
  calc
    1 = ∑ j ∈ range (k+1), w k j := (hw.2 k).symm
    _ ≤ average w P k := sum_le_sum fun j _ =>
      le_mul_of_one_le_right (hw.1 k j) (hM _ (hk.trans (by simp))).le

/-- A polynomial with averages tending to zero vanishes. See `lem:average`. -/
theorem averageZero (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ) (hw : weights w)
    (h : Tendsto (average w P) atTop (𝓝 0)) : P = 0 := by
  by_cases hdeg : 0 < P.degree
  · exfalso
    rcases le_total 0 P.leadingCoeff with hpos|hneg
    · exact positiveLimit w P hw h (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos)
    have h1 : Tendsto (average w (-P)) atTop (𝓝 0) := by
      have hi : average w (-P) = fun k => -(average w P k) := by
        ext k
        simp [average]
      rw [hi]
      simpa only [neg_zero] using h.neg
    apply positiveLimit w (-P) hw h1
    apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
    · simpa using hdeg
    · simpa using hneg
  have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
  have hs (k : ℕ) : average w P k = P.coeff 0 := by
    unfold average
    nth_rw 1 [hc]
    simp_rw [Polynomial.eval_C, ← sum_mul, hw.2, one_mul]
  rw [funext hs] at h
  have hz : P.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact hc.trans (by rw [hz, map_zero])

/-- Extract successive coefficients of a smoothed expansion with negligible remainder. See `thm:cancellation`. -/
theorem cancellation (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (p : ℕ) (hw : weights w) (hx : ∀ k, 0 < x k)
    (hd : ∀ i < p, ∀ j : ℕ, 0 < j →
      Tendsto (fun k => average w (P i) k * (x k)^j) atTop (𝓝 0))
    (he : ∀ i < p, Tendsto (fun k => expansion w x P p k / (x k)^i) atTop (𝓝 0)) :
    ∀ i < p, P i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    apply averageZero w (P i) hw
    let f (j k : ℕ) := average w (P j) k * (x k)^j / (x k)^i
    let s := (range p).erase i
    have hs (j : ℕ) (hj : j ∈ s) : Tendsto (f j) atTop (𝓝 0) := by
      obtain ⟨hne,hjp⟩ := mem_erase.mp hj
      have hp := mem_range.mp hjp
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · simp [f, ih j hlt hp, average]
      have hf : f j = fun k => average w (P j) k * (x k)^(j-i) := by
        ext k
        simp only [f, pow_sub₀ _ (hx k).ne' hgt.le, div_eq_mul_inv, mul_assoc]
      rw [hf]
      exact hd j hp _ (by omega)
    have hsum : Tendsto (fun k => ∑ j ∈ s, f j k) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (a := fun _ => 0) s hs
    have hid (k : ℕ) : expansion w x P p k / (x k)^i -
        (∑ j ∈ s, f j k) = average w (P i) k := by
      unfold expansion
      rw [div_eq_mul_inv, sum_mul]
      change (∑ j ∈ range p, f j k) - (∑ j ∈ s, f j k) = _
      rw [← add_sum_erase _ _ (mem_range.mpr hi), add_sub_cancel_right]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (hx k).ne')
    simpa only [hid, sub_zero] using (he i hi).sub hsum

end SelectiveCoefficients
