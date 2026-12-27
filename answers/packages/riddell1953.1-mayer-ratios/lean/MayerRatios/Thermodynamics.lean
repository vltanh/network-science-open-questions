module

public import MayerRatios.Balanced

/-! Logarithmic volume cost and convergence of the pressure from finite blocks. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Linear cost of a log volume after adding the variation of basal offsets. -/
theorem block_cost {ι : Type*} (s : Finset ι) (a b ψ : ι → ℝ)
    (M budget variation : ℝ) (hM : 1 ≤ M)
    (ha : ∀ i ∈ s, 0 < meanOffset (a i) (ψ i))
    (hb : ∑ i ∈ s, M * meanOffset (b i) (ψ i) ≤ budget)
    (hv : ∑ i ∈ s, M * (a i - b i) ≤ variation) :
    ∑ i ∈ s, 3 * (M - 1) * Real.log (meanOffset (a i) (ψ i))
      ≤ 3 * budget + 3 / 2 * variation - 3 * M * s.card + 3 * s.card := by
  have h₁ : ∀ i ∈ s, 3 * (M - 1) * Real.log (meanOffset (a i) (ψ i))
      ≤ 3 * (M * meanOffset (b i) (ψ i)) + 3 / 2 * (M * (a i - b i)) - (3 * M - 3) := by
    intro i hi
    have h₂ := ha i hi
    have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₂)
      (by linarith : 0 ≤ 3 * (M - 1))
    unfold meanOffset at *
    linarith
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum _ _ (3 / 2 : ℝ), Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Eventual fixed-block lower bounds, estimates on the current scale,
and one-sided comparison of the linear volumes give a common limit. -/
theorem pressure_limit {g e d : ℕ → ℝ} {Q : ℝ → ℝ} {k : ℝ → ℕ} {K : ℕ}
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (reach : ∀ T : ℝ, ∀ᶠ j in atTop, ∃ t ≥ T, k t = j)
    (current : ∀ᶠ t in atTop, |Q t - g (k t)| ≤ d (k t))
    (lower : ∀ i ≥ K, ∀ᶠ t in atTop, g i - e i ≤ Q t)
    (compare : ∀ i ≥ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, g j ≤ g i + e i + δ) :
    ∃ γ : ℝ, Tendsto g atTop (𝓝 γ) ∧ Tendsto Q atTop (𝓝 γ) ∧
      (∀ i ≥ K, |g i - γ| ≤ e i) ∧ (∀ᶠ t in atTop, |Q t - γ| ≤ e (k t) + d (k t)) := by
  have one : ∀ i ≥ K, ∀ᶠ j in atTop, g i - e i ≤ g j + d j := by
    intro i hi
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((lower i hi).and current)
    filter_upwards [reach T] with j hj
    obtain ⟨t, ht, rfl⟩ := hj
    obtain ⟨hl, hc⟩ := hT t ht
    linarith [(abs_le.mp hc).2]
  have hC : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have heu := he.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 8 by positivity))
    have hdu := hd.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 8 by positivity))
    obtain ⟨i, hi, hei⟩ := ((eventually_ge_atTop K).and heu).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((one i hi).and ((compare i hi (δ / 8) (by positivity)).and hdu))
    refine ⟨N, ?_⟩
    intro m hm n hn
    obtain ⟨hm₁, hm₂, em⟩ := hN m hm
    obtain ⟨hn₁, hn₂, en⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]
    change e i < δ / 8 at hei
    change d m < δ / 8 at em
    change d n < δ / 8 at en
    constructor <;> linarith
  obtain ⟨γ, hg⟩ := cauchySeq_tendsto_of_complete hC
  have hQ : Tendsto Q atTop (𝓝 γ) := by
    have hf := hg.comp hk
    have hc := hd.comp hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hf.sub hc) (by simpa using hf.add hc) ?_ ?_
    · filter_upwards [current] with t ht
      change g (k t) - d (k t) ≤ Q t
      linarith [(abs_le.mp ht).1]
    · filter_upwards [current] with t ht
      change Q t ≤ g (k t) + d (k t)
      linarith [(abs_le.mp ht).2]
  have herr : ∀ i ≥ K, |g i - γ| ≤ e i := by
    intro i hi
    rw [abs_le]
    constructor
    · by_contra! h
      have hδ : 0 < (γ - g i - e i) / 2 := by linarith
      linarith [le_of_tendsto hg (compare i hi _ hδ)]
    · linarith [ge_of_tendsto hQ (lower i hi)]
  refine ⟨γ, hg, hQ, herr, ?_⟩
  filter_upwards [current, hk.eventually (eventually_ge_atTop K)] with t ht hkt
  linarith [herr (k t) hkt, abs_sub_le (Q t) (g (k t)) γ]

end

end MayerRatios
