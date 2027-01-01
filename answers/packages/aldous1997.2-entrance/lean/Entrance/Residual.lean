module

public import Entrance.Maximal

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Passage

variable {Ω : Type}
variable {B J : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {s t p₁ τ κ : ℝ} {c : ℕ → ℝ}

/-- On no prefix arrivals, only the deterministic compensator remains. -/
theorem prefix_absent {m : ℕ} {u : ℝ} {ω : Ω} (h : ω ∈ noPrefix c T m u) :
    jumpPrefix c T m ω u = -(squareSum c m * u) := by
  rw [jumpPrefix, squareSum, sum_mul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rcases h i hi with h0 | ht
  · rw [h0]
    ring
  · rw [ite_eq_right ht.not_ge]
    ring

theorem peak_bound {H : Ω → ℝ → ℝ} {u : ℝ} (hu : 0 < u) (ω : Ω)
    (hb : BddAbove (H ω '' Set.Icc 0 u)) :
    IsLUB (H ω '' Set.Icc 0 u) (peak H u ω) :=
  isLUB_csSup ⟨_, 0, ⟨le_rfl, hu.le⟩, rfl⟩ hb

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem terminal_test (h : ProcessFacts μ B J T s t p₁ τ κ c)
    (hk : 0 < κ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-(u * ∑ i ∈ range m, c i)) *
      (∫ ω, normalTail ((s + (τ-squareSum c m)*u - κ*u^2/2 +
        (J ω u - jumpPrefix c T m ω u))/Real.sqrt (κ*u)) ∂μ) ≤
      μ.real {ω | s < peak (height B J τ κ) u ω} := by
  rw [← h.avoidance m u hu, ← h.gaussian hk m u hu (s+(τ-squareSum c m)*u-κ*u^2/2)]
  refine measureReal_mono ?_
  intro ω hω
  obtain ⟨hn, hb⟩ := hω
  change Real.sqrt κ * B ω u + (J ω u - jumpPrefix c T m ω u) <
    -(s+(τ-squareSum c m)*u-κ*u^2/2) at hb
  rw [prefix_absent hn] at hb
  have hl : s < height B J τ κ ω u := by unfold height; linarith
  exact hl.trans_le ((peak_bound (H := height B J τ κ) hu ω (h.bounds u hu ω).1).1
    ⟨u, ⟨hu.le, le_rfl⟩, rfl⟩)

theorem residual_test (h : ProcessFacts μ B J T s t p₁ τ 1 c) :
    ResidualFacts s τ c (fun u => μ.real {ω | s < peak (height B J τ 1) u ω}) := by
  refine ⟨Ω, inferInstance, μ, inferInstance, fun m u ω => J ω u - jumpPrefix c T m ω u, ?_⟩
  intro m
  filter_upwards [positiveTime] with u hu
  obtain ⟨hi, hi', h₁, h₂, hv⟩ := h.residual m u hu
  exact ⟨hi, hi', h₁, h₂, hv, by simpa only [one_mul] using terminal_test h zero_lt_one m hu⟩

private theorem residual_square {u R x y : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hl : -(u^2 * R / 2) ≤ x) (hh : x ≤ 0) (hv : y - x^2 ≤ u * R) :
    y ≤ (R + R^2/4) * u := by
  have hm : x^2 ≤ (u^2 * R / 2)^2 := by
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hh) (by linarith) 2
  have hp : u^4 ≤ u := by
    simpa using pow_le_pow_of_le_one hu.le hu'.le (show 1 ≤ 4 by decide)
  linarith only [hm, hv, mul_le_mul_of_nonneg_right hp (sq_nonneg R)]

private theorem slack_bound {G : ℝ → ℝ} (hg : Antitone G) (hg' : ∀ x, G x ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) (h z : ℝ) :
    (1 - z^2/ε^2) * G (h+ε) ≤ G (h+z) := by
  rcases le_total z ε with hz | hz
  · refine le_trans ?_ (hg (add_le_add_right hz h))
    exact mul_le_of_le_one_left (hg' _).1 (sub_le_self _ (by positivity))
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (hg' _).1) (hg' _).1
    exact sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hε)).mpr (pow_le_pow_left₀ hε.le hz 2))

private theorem slack_integral {Z : Ω → ℝ} {ε b V : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hZ : Integrable Z μ) (hZ' : Integrable (fun ω => (Z ω)^2) μ)
    (hv : (∫ ω, (Z ω)^2 ∂μ) ≤ V) (h : ℝ) :
    (1-V/ε^2) * normalTail ((h+ε)/Real.sqrt b) ≤
      ∫ ω, normalTail ((h+Z ω)/Real.sqrt b) ∂μ := by
  let G := fun z => normalTail (z / Real.sqrt b)
  obtain ⟨ha, hc, _, hr⟩ := normalTailShape b hb
  have hi : Integrable (fun ω => G (h+Z ω)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (hc.comp_aestronglyMeasurable ((integrable_const h).add hZ).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr _).1]
      exact (hr _).2
  have hleft : Integrable (fun ω => (1-(Z ω)^2/ε^2) * G (h+ε)) μ :=
    ((integrable_const _).sub (hZ'.div_const _)).mul_const _
  have hm := integral_mono hleft hi (fun ω => slack_bound ha hr hε h (Z ω))
  rw [integral_mul_const, integral_sub (integrable_const _) (hZ'.div_const _),
    integral_const, probReal_univ, one_smul, integral_div] at hm
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right hv (sq_nonneg _)) _) (hr _).1) hm

theorem terminal (h : ProcessFacts μ B J T s t p₁ τ κ c)
    (hk : 0 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ → ℝ, Tendsto η (𝓝[>] 0) (𝓝 1) ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, η u *
      normalTail ((s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u)) ≤
      μ.real {ω | s < peak (height B J τ κ) u ω} := by
  let K := jumpCubic c + (jumpCubic c)^2/4
  refine ⟨fun u => 1-K*u/ε^2, ?_, ?_⟩
  · simpa only [mul_zero, zero_div, sub_zero] using
      tendsto_const_nhds (x := (1:ℝ)) |>.sub ((atZero.const_mul K).div_const (ε^2))
  filter_upwards [positiveTime, atZero.eventually (eventually_lt_nhds zero_lt_one)]
    with u hu hu'
  obtain ⟨hi, hi', h₁, h₂, hv⟩ := h.residual 0 u hu
  have hsq := residual_square hu hu' h₁ h₂ hv
  have hb := slack_integral hε (mul_pos hk hu) hi hi' hsq (s+τ*u-κ*u^2/2)
  have ht := terminal_test h hk 0 hu
  simp only [range_zero, sum_empty, mul_zero, neg_zero, Real.exp_zero, one_mul,
    squareSum, sub_zero] at ht
  rw [show s+ε+τ*u-κ*u^2/2 = s+τ*u-κ*u^2/2+ε by ring]
  exact hb.trans ht

end Passage

end Entrance
