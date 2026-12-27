module

public import MayerRatios.Virial

/-! An explicit bound at the negative edge from the contact differential inequality. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem decreasing {a r : ℝ} (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ico a r, ∃ D ≤ 0, HasDerivAt f D t) :
    AntitoneOn f (Set.Ico a r) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, _, h⟩ := hf t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, _, h⟩ := hf t (interior_subset ht)
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hi, h⟩ := hf t (interior_subset ht)
    exact h.deriv.le.trans hi

private theorem simplify_ode {c U Q D : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hc : 0 < c) (hQ : 0 < Q) (hq : Q ≤ U)
    (ode : c * U ^ (d + 2) ≤ D * Q ^ d) :
    c * U ^ 3 ≤ Q * D ∧ 0 ≤ D := by
  have hu : 0 < U := hQ.trans_le hq
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (le_trans (by positivity) ode)
    (pow_pos hQ _)
  refine ⟨?_, hD⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  apply (mul_le_mul_iff_left₀ (pow_pos hu j)).mp
  calc
    _ = c * U ^ (j.succ + 2) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ D * Q ^ j.succ := ode
    _ = Q * D * Q ^ j := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le hq _) (by positivity)

private theorem pressure_bound {a r c : ℝ} {d : ℕ} {Q U D : ℝ → ℝ}
    (har : a < r) (hd : 1 ≤ d) (hc : 0 < c)
    (hQ : ∀ t ∈ Set.Ico a r, 0 < Q t ∧ Q t ≤ U t)
    (hQ' : ∀ t ∈ Set.Ico a r, HasDerivAt Q (U t) t)
    (hU' : ∀ t ∈ Set.Ico a r, HasDerivAt U (D t) t)
    (ode : ∀ t ∈ Set.Ico a r, c * U t ^ (d + 2) ≤ D t * Q t ^ d) :
    ∀ t ∈ Set.Ico a r, Q t ≤ Q a + (1 + r - a) / c := by
  have hm : AntitoneOn (fun t => Q t / U t + c * Q t - t) (Set.Ico a r) := by
    apply decreasing
    intro t ht
    obtain ⟨hq, hqu⟩ := hQ t ht
    have hu := hq.trans_le hqu
    have hw := (simplify_ode hd hc hq hqu (ode t ht)).1
    refine ⟨_, ?_, (((hQ' t ht).div (hU' t ht) hu.ne').add
      ((hQ' t ht).const_mul c)).sub (hasDerivAt_id' t)⟩
    rw [sub_nonpos, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith
  intro t ht
  have ha : a ∈ Set.Ico a r := ⟨le_rfl, har⟩
  obtain ⟨hqa, hqu⟩ := hQ a ha
  obtain ⟨hqt, hqv⟩ := hQ t ht
  have hle := hm ha ht ht.1
  have h₁ := (div_le_one (hqa.trans_le hqu)).mpr hqu
  have h₂ := div_nonneg hqt.le (hqt.le.trans hqv)
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  linarith [ht.2]

private theorem reciprocal_control {a r c : ℝ} {d : ℕ} {U D : ℝ → ℝ}
    (hc : 0 < c) (hU : ∀ t ∈ Set.Ico a r, 0 < U t)
    (hU' : ∀ t ∈ Set.Ico a r, HasDerivAt U (D t) t)
    (ode : ∀ t ∈ Set.Ico a r, c * U t ^ (d + 2) ≤ D t) :
    ∀ t ∈ Set.Ico a r, (r - t) * U t ^ (d + 1) * ((d : ℝ) + 1) * c ≤ 1 := by
  let slope := ((d : ℝ) + 1) * c
  have hslope : 0 < slope := by unfold slope; positivity
  have hm : AntitoneOn (fun t => (U t ^ (d + 1))⁻¹ + slope * t) (Set.Ico a r) := by
    apply decreasing
    intro t ht
    have hu := hU t ht
    refine ⟨_, ?_, (((hU' t ht).pow (d + 1)).inv
      (show (U ^ (d + 1)) t ≠ 0 from (pow_pos hu _).ne')).add
      ((hasDerivAt_id' t).const_mul slope)⟩
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    rw [neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos, le_div_iff₀ (by positivity)]
    calc
      _ = (((d : ℝ) + 1) * U t ^ d) * (c * U t ^ (d + 2)) := by unfold slope; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ode t ht) (by positivity)
  intro t ht
  have hu := hU t ht
  have h : r ≤ t + (U t ^ (d + 1))⁻¹ / slope := by
    apply le_of_forall_lt_imp_le_of_dense
    intro s hs
    rw [← sub_le_iff_le_add', le_div_iff₀ hslope]
    by_cases hst : s ≤ t
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) hslope.le) (by positivity)
    have hs' : s ∈ Set.Ico a r := ⟨ht.1.trans (le_of_not_ge hst), hs⟩
    have hw := hm ht hs' (le_of_not_ge hst)
    have hn := inv_nonneg.mpr (pow_pos (hU s hs') (d + 1)).le
    linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hslope, inv_eq_one_div,
    le_div_iff₀ (by positivity)] at h
  unfold slope at h
  linarith

/-- If Q is positive, Q ≤ U, Q' = U and the contact inequality holds,
then Q stays bounded and the edge growth of U has exponent at most 1/(d+1). -/
theorem edge_bound {a r c : ℝ} {d : ℕ} {Q U D : ℝ → ℝ}
    (har : a < r) (hd : 1 ≤ d) (hc : 0 < c)
    (hQ : ∀ t ∈ Set.Ico a r, 0 < Q t ∧ Q t ≤ U t)
    (hQ' : ∀ t ∈ Set.Ico a r, HasDerivAt Q (U t) t)
    (hU' : ∀ t ∈ Set.Ico a r, HasDerivAt U (D t) t)
    (ode : ∀ t ∈ Set.Ico a r, c * U t ^ (d + 2) ≤ D t * Q t ^ d) :
    ∃ B > 0, ∀ t ∈ Set.Ico a r,
      Q t ≤ B ∧ (r - t) * U t ^ (d + 1) * ((d : ℝ) + 1) * c ≤ B ^ d := by
  let B := Q a + (1 + r - a) / c
  have hB : 0 < B := add_pos (hQ a ⟨le_rfl, har⟩).1 (div_pos (by linarith) hc)
  have hb : ∀ t ∈ Set.Ico a r, Q t ≤ B := pressure_bound har hd hc hQ hQ' hU' ode
  have hup : ∀ t ∈ Set.Ico a r, 0 < U t := fun t ht => (hQ t ht).1.trans_le (hQ t ht).2
  have hw : ∀ t ∈ Set.Ico a r, c / B ^ d * U t ^ (d + 2) ≤ D t := by
    intro t ht
    obtain ⟨hq, hqu⟩ := hQ t ht
    have hn := (simplify_ode hd hc hq hqu (ode t ht)).2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (ode t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (hb t ht) _) hn)
  refine ⟨B, hB, ?_⟩
  intro t ht
  refine ⟨hb t ht, ?_⟩
  have h := reciprocal_control (by positivity) hup hU' hw t ht
  rw [← mul_div_assoc, div_le_one (by positivity)] at h
  exact h

/-- The lower susceptibility bound in squared form, using the branching
point differential inequality and divergence at the edge. -/
theorem susceptibility {χ D : ℝ → ℝ} {r α : ℝ}
    (ha : 0 ≤ α) (hlim : Tendsto χ (𝓝[<] r) atTop)
    (hd : ∀ᶠ x in 𝓝[<] r, HasDerivAt χ (D x) x ∧
      D x ≤ 2 * χ x ^ 2 + α * x * χ x ^ 3) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r - x) * χ x ^ 2 * (2 * α * r + δ) := by
  intro δ hδ
  let s := 2 * α * r + δ
  have hw := hd.and (hlim.eventually (eventually_gt_atTop (4 / δ)))
  obtain ⟨a, har, h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hw
  have H : ∀ t ∈ Set.Ico a r, HasDerivAt χ (D t) t ∧ 0 < χ t ∧ 2 * D t ≤ s * χ t ^ 3 := by
    intro t ht
    obtain ⟨⟨hdt, hle⟩, h₁⟩ := h ht
    have h₂ := lt_trans (show (0 : ℝ) < 4 / δ by positivity) h₁
    have h₃ := (div_lt_iff₀ hδ).mp h₁
    refine ⟨hdt, h₂, ?_⟩
    unfold s
    linarith [mul_le_mul_of_nonneg_right h₃.le (sq_nonneg (χ t)),
      mul_le_mul_of_nonneg_right ht.2.le (show 0 ≤ α * χ t ^ 3 by positivity)]
  let f t := (χ t ^ 2)⁻¹ + s * t
  have hm : AntitoneOn (-f) (Set.Ico a r) := by
    apply decreasing
    intro t ht
    obtain ⟨h₁, h₂, h₃⟩ := H t ht
    refine ⟨_, ?_, ((((h₁.pow 2).inv
      (show (χ ^ 2) t ≠ 0 from (pow_pos h₂ _).ne')).add
      ((hasDerivAt_id' t).const_mul s))).neg⟩
    norm_num only [neg_nonpos, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    rw [neg_div, add_comm, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₃ h₂.le]
  have hl : Tendsto f (𝓝[<] r) (𝓝 (s * r)) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[<] r) (𝓝 r) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [f, Pi.inv_apply, inv_pow, zero_pow (by decide : 2 ≠ 0), zero_add]
      using (hlim.inv_tendsto_atTop.pow 2).add (hx.const_mul s)
  filter_upwards [Ico_mem_nhdsLT har] with t ht
  have h₁ : f t ≤ s * r := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with u hu
    exact neg_le_neg_iff.mp (hm ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1)
  have h₂ := (H t ht).2.1
  unfold f at h₁
  rw [← le_sub_iff_add_le, inv_eq_one_div, div_le_iff₀ (by positivity)] at h₁
  change 1 ≤ (r - t) * χ t ^ 2 * s
  linarith

end

end MayerRatios
