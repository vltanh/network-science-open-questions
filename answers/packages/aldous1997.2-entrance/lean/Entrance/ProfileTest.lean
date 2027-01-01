module

public import Entrance.Tails

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

variable {s τ κ : ℝ} {c : ℕ → ℝ} {p lo hi : ℝ → ℝ}

private theorem prefixBound (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3))
    {u θ : ℝ} (hu : 0 < u) (hθ : 0 < θ) (δ : ℝ) (m : ℕ) :
    prefixTest s τ κ c u θ δ m ≤ Real.exp (-θ * (s - δ - |τ| * u - κ*u^2/2) +
      κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*jumpCubic c/2) := by
  let d := fun i : Fin m => c i.val
  have hp : ∑ i, penalty (d i) θ ≤ jumpRate c θ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => penalty (c i) θ) m]
    exact (penalty_summable hθ.le hc h3).sum_le_tsum _
      (fun i _ => (penalty_bounds (hc i) hθ.le).1)
  have hq : ∑ i, d i ^ 3 ≤ jumpCubic c := by
    rw [Fin.sum_univ_eq_sum_range (fun i => c i ^ 3) m]
    exact h3.sum_le_tsum _ (fun i _ => pow_nonneg (hc i) _)
  have ht := jumpTransform _ d u θ (fun i => hc _) hu.le hθ.le
  unfold prefixTest
  refine le_trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp hu.le,
    mul_le_mul_of_nonneg_left hq (show 0 ≤ u^2*θ/2 by positivity)]

/-- The finite prefix tests bound weak crossing at the exact level.
See `lem:prefix-upper`. -/
theorem prefixUpper (s τ κ : ℝ) (c : ℕ → ℝ) (hi : ℝ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3))
    (h : PrefixFacts s τ κ c hi) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      hi u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*jumpCubic c/2) := by
  filter_upwards [positiveTime, h] with u hu hpre
  intro θ hθ
  let g := fun δ : ℝ => Real.exp (-θ * (s - δ - |τ| * u - κ*u^2/2) +
    κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*jumpCubic c/2)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    change ContinuousAt g 0
    unfold g
    fun_prop
  have h0 : hi u ≤ g 0 := by
    apply ge_of_tendsto hg
    filter_upwards [positiveTime] with δ hδ
    by_contra! hh
    obtain ⟨v, hv, hv'⟩ := exists_between hh
    obtain ⟨m, hm⟩ := (hpre θ hθ δ hδ v hv').exists
    exact hv.not_ge (hm.trans (prefixBound hc h3 hu hθ δ m))
  simpa only [g, sub_zero] using h0

private def normalFactor (s : ℝ) := (Real.sqrt (2*Real.pi))⁻¹ / s

private theorem factor_pos (hs : 0 < s) : 0 < normalFactor s := by
  unfold normalFactor
  positivity

private theorem reflectionNorm (hs : 0 < s) (h : ReflectionBounds s τ 0 p) :
    normalizes p (s^2) (2 * normalFactor s * Real.exp (-(s*τ))) := by
  simpa only [add_zero, normalFactor] using reflectionLimit s τ 0 p hs h

private theorem profileVariance {t : ℝ}
    (hs : 0 < s) (hp : BrownianFacts s t p)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3)) (hk : 0 ≤ κ)
    (h : PathFacts s t (p 1) τ κ c lo hi)
    (hsand : ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u) : κ = 1 := by
  have hL : 0 < 2 * normalFactor s * Real.exp (-(s*t)) :=
    mul_pos (mul_pos (by norm_num) (factor_pos hs)) (Real.exp_pos _)
  refine varianceRate s τ κ (jumpCubic c) _ p c hs hk hL hc h3
    (reflectionNorm hs hp.reflection) ?_ ?_
  · filter_upwards [positiveTime, prefixUpper s τ κ c hi hc h3 h.prefixBound] with u hu hb
    exact fun θ hθ => (hsand u hu).2.trans (hb θ hθ)
  · intro hk' ε hε
    obtain ⟨η, hη, hη'⟩ := h.terminal hk' ε hε
    refine gaussianLower s ε τ κ η p hs hε hk' hη ?_
    filter_upwards [positiveTime, hη'] with u hu hu'
    exact hu'.trans (hsand u hu).1

private theorem moment_residual {u J x y : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hl : -(u^2 * J / 2) ≤ x) (hh : x ≤ 0) (hv : y - x^2 ≤ u * J) :
    y ≤ (J + J^2/4) * u := by
  have hm : x^2 ≤ (u^2 * J / 2)^2 := by
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hh) (by linarith) 2
  have hp : u^4 ≤ u := by
    simpa using pow_le_pow_of_le_one hu.le hu'.le (show 1 ≤ 4 by decide)
  linarith only [hm, hv, mul_le_mul_of_nonneg_right hp (sq_nonneg J)]

private theorem profileSquares {t : ℝ}
    (hs : 0 < s) (hp : BrownianFacts s t p) (h : ResidualFacts s τ c lo)
    (hlo : ∀ u : ℝ, 0 < u → lo u ≤ p u) :
    ∃ C, IsLUB (Set.range (squareSum c)) C := by
  obtain ⟨Ω, mΩ, μ, hμ, Z, hZ⟩ := h
  let J := jumpCubic c
  let G := fun u z => normalTail (z / Real.sqrt u)
  have ht : ∀ v : ℝ, normalizes (fun u => G u (s+v*u-u^2/2)) (s^2)
      (normalFactor s * Real.exp (-(s*v))) := by
    intro v
    have he : ∀ u : ℝ, s+v*u-u^2/2 = s+v*u+(-1/2)*u^2 := fun u => by ring
    simp_rw [he]
    exact normalShift s v (-1/2) hs
  have hb := shortBudget Ω μ Z G p c s t τ (J + J^2/4) _ hs (factor_pos hs)
    (reflectionNorm hs hp.reflection) normalTailShape ht
  suffices hh : ∃ C, IsLUB (Set.range (squareSum c)) C ∧
      C ≤ τ + 2 * (J + J^2/4) / s - t + Real.log 2 / s by
    obtain ⟨C, hc, _⟩ := hh
    exact ⟨C, hc⟩
  apply hb
  intro m
  filter_upwards [positiveTime, atZero.eventually (eventually_lt_nhds zero_lt_one), hZ m]
    with u hu hu' hz
  obtain ⟨hi, hi', hneg, hle, hv, he⟩ := hz
  exact ⟨hi, hi', hle, moment_residual hu hu' hneg hle hv, he.trans (hlo u hu)⟩

private theorem profileDrift {t C : ℝ}
    (hs : 0 < s) (hp : BrownianFacts s t p) (hC : IsLUB (Set.range (squareSum c)) C)
    (h : ShiftFacts s τ C c lo hi) (hsand : ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u) :
    τ - C = t := by
  obtain ⟨R, H, W, hR, hH, hW, hl, hh⟩ := h
  refine driftAtLevel c s t τ C _ p R H W hs (factor_pos hs) hC
    (reflectionNorm hs hp.reflection) (reflectionNorm hs hR)
    (fun ε hε => reflectionLimit s (τ-C) ε (H ε) hs (hH ε hε)) hW ?_ ?_
  · intro ε hε
    filter_upwards [positiveTime, hl ε hε] with u hu hu'
    exact hu'.trans (hsand u hu).1
  · filter_upwards [positiveTime, hh] with u hu hu'
    exact (hsand u hu).2.trans hu'

/-- Strict and weak comparisons at the observed level identify all profile parameters.
See `thm:profile-identification`. -/
theorem identifyProfile (s t τ b : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ) (lo hi : ℝ → ℝ)
    (hs : 0 < s) (hp : BrownianFacts s t p)
    (hc : ∀ i, 0 ≤ c i) (ha : Antitone c) (h3 : Summable (fun i => c i ^ 3))
    (hb : jumpCubic c ≤ b) (h : PathFacts s t (p 1) τ (b-jumpCubic c) c lo hi)
    (hsand : ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u) :
    τ = t ∧ b = 1 ∧ ∀ i, c i = 0 := by
  have hk := profileVariance hs hp hc h3 (sub_nonneg.mpr hb) h hsand
  obtain ⟨C, hC⟩ := profileSquares hs hp (h.residual hk) (fun u hu => (hsand u hu).1)
  have hd := profileDrift hs hp hC (h.shift hk C hC) hsand
  obtain ⟨Ω, mΩ, μ, hμ, B, R, M, N, T, hM, hR, hN, hpos, hm, heq, heq'⟩ :=
    h.support hk C hC hd
  have hit : μ.real {ω | s ≤ M ω} ≤ μ.real {ω | s ≤ N ω} := by
    rw [heq, heq']
    exact (hsand 1 zero_lt_one).2
  obtain ⟨ht, hz⟩ := identifyAtLevel Ω μ B R M N T c τ t C s hc ha hC hd
    (fun ω u hu => (hM ω).1 (Set.mem_image_of_mem (B ω) hu)) hR hN hpos hm hit
  have hzero : jumpCubic c = 0 := by simp [jumpCubic, hz]
  exact ⟨ht, by simpa only [hzero, sub_zero] using hk, hz⟩

end Entrance
