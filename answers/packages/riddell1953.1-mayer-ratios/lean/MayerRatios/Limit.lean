module

public import MayerRatios.Mixtures

/-! Consecutive ratios from growth, independent choices and an exponential exception. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {t c ε q : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}

private theorem negligible
    (pos : ∀ n, 0 < v n)
    (slow : Tendsto (fun n : ℕ => Real.log (v n) / n) atTop (𝓝 0))
    (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fun n => q ^ n / v n) atTop (𝓝 0) := by
  have hn := Real.log_neg hq hq'
  let b := Real.exp (Real.log q / 2)
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb')
  · exact Eventually.of_forall fun n => div_nonneg (by positivity) (pos n).le
  filter_upwards [slow.eventually (lt_mem_nhds (show Real.log q / 2 < 0 by linarith)),
    eventually_ge_atTop 1] with n h hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hm := (lt_div_iff₀ hp).mp h
  apply (Real.log_le_log_iff (div_pos (pow_pos hq n) (pos n)) (pow_pos hb n)).mp
  rw [Real.log_div (by positivity) (pos n).ne', Real.log_pow, Real.log_pow]
  unfold b
  rw [Real.log_exp]
  linarith

private theorem floor_charge {α g : ℝ} (hg : 1 < g) (n : ℕ) :
    (g ^ ⌊α * n⌋₊)⁻¹ ≤ g * Real.exp (-α * Real.log g) ^ n := by
  have hg' : 0 < g := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_inv, Real.log_pow, Real.log_mul hg'.ne' (by positivity), Real.log_pow, Real.log_exp]
  nlinarith only [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (α * n)) (Real.log_pos hg)]

private theorem ratio_near
    (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (pos : ∀ n, 0 < v n) (cap : ∀ n, v n ≤ 1)
    (slow : Tendsto (fun n : ℕ => Real.log (v n) / n) atTop (𝓝 0))
    (hq : 0 < q) (hq' : q < 1)
    (hr : ∀ᶠ n in atTop, rare t c a n ≤ q ^ n)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop, 1 - 2 * ε < v (n + 1) / v n ∧ v (n + 1) / v n < 1 + 2 * ε := by
  let g := 1 + ε / 2
  let α := ε * t * c / 24
  let b := Real.exp (-α * Real.log g)
  have hg : 1 < g := by unfold g; linarith
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1 := by
    have h₁ : ε * t ≤ 1 := (mul_le_of_le_one_left ht.le he').trans ht'
    have h₂ := (mul_le_of_le_one_left hc.le h₁).trans hc'
    unfold α
    linarith
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith)
    (Real.log_pos hg))
  have hs : Tendsto (fun n => (q ^ n + g * b ^ n) / v n) atTop (𝓝 0) := by
    have h := (negligible pos slow hq hq').add ((negligible pos slow hb hb').const_mul g)
    simpa [add_div, mul_div_assoc] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  filter_upwards [hs.eventually (gt_mem_nhds he), eventually_ge_atTop N] with n h nN
  have hδ := (div_lt_iff₀ (pos n)).mp h
  let J := ⌊α * n⌋₊
  have hJ : (J : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hin : J ≤ n := by
    exact_mod_cast hJ.trans (mul_le_of_le_one_left (by positivity) hα')
  obtain ⟨hu, hl⟩ := mixture_window ht ht' he he' hc ha hv cap
    (show 24 * (J : ℝ) ≤ ε * t * c * n by unfold α at hJ; linarith) hin
  have hJ' : ((1 + ε / 2) ^ J)⁻¹ ≤ g * b ^ n := floor_charge hg n
  have hr₀ := hN n nN
  have hr₁ : rare t c a (n + 1) ≤ q ^ n := by
    refine (hN _ (by omega)).trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hq'.le
  constructor
  · apply (lt_div_iff₀ (pos n)).mpr
    rcases le_total (v (n + 1)) (v n) with hle | hle
    · linarith [mul_le_mul_of_nonneg_left hle he.le]
    · nlinarith [pos n]
  · apply (div_lt_iff₀ (pos n)).mpr
    linarith

/-- Ratio limit for a shifted binomial mixture normalized at its radius. -/
theorem mixture_ratio
    (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (pos : ∀ n, 0 < v n) (cap : ∀ n, v n ≤ 1)
    (slow : Tendsto (fun n : ℕ => Real.log (v n) / n) atTop (𝓝 0))
    (hq : 0 < q) (hq' : q < 1)
    (hr : ∀ᶠ n in atTop, rare t c a n ≤ q ^ n) :
    Tendsto (fun n => v (n + 1) / v n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he : 0 < min 1 (δ / 2) := lt_min one_pos (by linarith)
  filter_upwards [ratio_near ht ht' hc hc' ha hv pos cap slow hq hq' hr he (min_le_left _ _)]
    with n h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.1, h.2, min_le_right (1 : ℝ) (δ / 2)]

end

end MayerRatios
