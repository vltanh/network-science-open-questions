module

public import Entrance.Variance

/-! Clipping and Jensen's inequality for the square budget. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private theorem clipping {s : ℝ} (hs : 0 < s) (z : ℝ) :
    max z (-s/2) ≤ z + 2/s*z^2 := by
  apply max_le (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hs]
  nlinarith [sq_nonneg (2*z+s/2)]

/-- Truncating a residual at negative half level permits Jensen on the positive half-line. See `lem:clipped-jensen`. -/
theorem clippedJensen (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (G : ℝ → ℝ) (s h K u : ℝ) (hs : 0 < s) (hh : s/2 ≤ h)
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω => Z ω ^ 2) μ)
    (he : (∫ ω, Z ω ∂μ) ≤ 0) (h2 : (∫ ω, Z ω ^ 2 ∂μ) ≤ K*u)
    (ha : Antitone G) (hc : Continuous G) (hv : ConvexOn ℝ (Set.Ici 0) G)
    (hb : ∀ z, G z ∈ Set.Icc (0:ℝ) 1) :
    G (h + 2*K/s*u) ≤ ∫ ω, G (h + Z ω) ∂μ := by
  let W (ω : Ω) := max (Z ω) (-s/2)
  have hw : Integrable W μ := hZ.sup (integrable_const _)
  have hI : (∫ ω, W ω ∂μ) ≤ 2*K/s*u := by
    have h := integral_mono hw (hZ.add (hZ2.const_mul (2/s))) (fun ω => clipping hs (Z ω))
    simp only [Pi.add_apply] at h
    rw [integral_add hZ (hZ2.const_mul (2/s)),integral_const_mul] at h
    rw [show 2*K/s*u = 2/s * (K*u) by ring]
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/s by positivity)]
  have gi {f : Ω → ℝ} (hf : Integrable f μ) : Integrable (G ∘ f) μ := by
    refine (integrable_const (1:ℝ)).mono' (hc.comp_aestronglyMeasurable hf.1) ?_
    exact Eventually.of_forall fun ω => by
      simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
      exact (hb _).2
  have hi : Integrable (fun ω => h + W ω) μ := (integrable_const _).add hw
  have he' : (∫ ω, h + W ω ∂μ) ≤ h + 2*K/s*u := by
    rw [integral_add (integrable_const _) hw,integral_const,probReal_univ,one_smul]
    exact add_le_add_right hI _
  have mem : ∀ᵐ ω ∂μ, h + W ω ∈ Set.Ici 0 := Eventually.of_forall fun ω =>
    show 0 ≤ h + W ω by unfold W; linarith [le_max_right (Z ω) (-s/2)]
  exact (ha he').trans ((hv.map_integral_le hc.continuousOn isClosed_Ici
    mem hi (gi hi)).trans (integral_mono (gi hi) (gi ((integrable_const h).add hZ))
      (fun ω => ha (add_le_add_right (le_max_left _ _) _))))

theorem no_prefix_limit (c : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun u => Real.exp (-(u * ∑ i ∈ range m, c i))) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((atZero.mul_const (∑ i ∈ range m, c i)).neg.rexp)

/-- The one-level Gaussian comparison bounds every finite square sum. See `lem:short-budget`. -/
theorem shortBudget (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → ℝ → Ω → ℝ) (G : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (s t τ K d : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hg : ∀ u : ℝ, 0 < u → Antitone (G u) ∧ Continuous (G u) ∧
      ConvexOn ℝ (Set.Ici 0) (G u) ∧ ∀ z, G u z ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ v, normalizes (fun u => G u (s+v*u-u^2/2)) (s^2) (d*Real.exp (-(s*v))))
    (hZ : ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Integrable (Z m u) μ ∧ Integrable (fun ω => Z m u ω ^ 2) μ ∧
      (∫ ω, Z m u ω ∂μ) ≤ 0 ∧ (∫ ω, Z m u ω ^ 2 ∂μ) ≤ K*u ∧
      Real.exp (-(u * ∑ i ∈ range m, c i)) *
        (∫ ω, G u (s + (τ-squareSum c m)*u - u^2/2 + Z m u ω) ∂μ) ≤ p u) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ + 2*K/s - t + Real.log 2 / s := by
  have hb (m : ℕ) : squareSum c m ≤ τ + 2*K/s - t + Real.log 2 / s := by
    let v := τ - squareSum c m + 2*K/s
    have hh : ∀ᶠ u : ℝ in 𝓝[>] 0, s/2 ≤ s + (τ-squareSum c m)*u - u^2/2 := by
      have h := ((atZero.const_mul (τ-squareSum c m)).const_add s).sub
        ((atZero.pow 2).div_const 2)
      norm_num at h
      exact h.eventually_const_le (by linarith)
    have hl : ∀ᶠ u : ℝ in 𝓝[>] 0, Real.exp (-(u * ∑ i ∈ range m, c i)) *
        G u (s+v*u-u^2/2) ≤ p u := by
      filter_upwards [positiveTime,hZ m,hh] with u hu hz hh'
      obtain ⟨hi,hi2,he,h2,hp⟩ := hz
      obtain ⟨ha,hc,hv,hb⟩ := hg u hu
      rw [show s+v*u-u^2/2 = s+(τ-squareSum c m)*u-u^2/2 + 2*K/s*u by unfold v; ring]
      exact le_trans (mul_le_mul_of_nonneg_left
        (clippedJensen Ω μ (Z m u) (G u) s _ K u hs hh' hi hi2 he h2 ha hc hv hb)
        (Real.exp_pos _).le) hp
    have ht' := ht v
    unfold normalizes at ht' hn
    have he := le_of_tendsto_of_tendsto ((no_prefix_limit c m).mul ht') hn (by
      filter_upwards [hl,positiveTime] with u hu hu'
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hu (gaussianScale_pos hu' _).le)
    rw [one_mul,show 2*d*Real.exp (-(s*t)) =
      d*(2*Real.exp (-(s*t))) by ring] at he
    have he' := le_of_mul_le_mul_left he hd
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp] at he'
    unfold v at he'
    rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    linarith
  have hu : τ + 2*K/s - t + Real.log 2 / s ∈ upperBounds (Set.range (squareSum c)) := by
    rintro _ ⟨m,rfl⟩
    exact hb m
  have lub := isLUB_csSup (Set.range_nonempty (squareSum c)) ⟨_,hu⟩
  exact ⟨_,lub,lub.2 hu⟩

end Entrance
