module

public import MayerRatios.SectorTiePhase

@[expose] public section

namespace MayerRatios.Sector.Tie

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {z s t : ℂ} {C : ℝ}

private lemma squared_norm (s : ℂ) : ‖s‖^2 = s.re^2+s.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

private lemma deficit {A S Z e : ℝ} (ha : 1 ≤ A) (hs : S ≤ A) (hz : 0 ≤ Z)
    (he : 0 ≤ e) (he' : e ≤ 1/2) (hl : A*(Z-S) ≤ e*Z) : Z ≤ S+2*e := by
  have hp := zero_lt_one.trans_le ha
  have h : Z ≤ 2*A := by
    have h₁ : e*Z ≤ A/2*Z := mul_le_mul_of_nonneg_right (by linarith only [ha,he']) hz
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,h₁,mul_le_mul_of_nonneg_left hs hp.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl,mul_le_mul_of_nonneg_left h he]

/-- A competitor to the right has imaginary part controlled by that of the first root. -/
lemma compare (ht : Thresholds 1 τ) (hc : 0 ≤ C)
    (hb : ∃ b, (1+s.re^2) * moment τ s.re b ≤ C * base τ s.re)
    (hy : |s.im| ≤ 1) (he : C*s.im^2 ≤ 1/2)
    (hs : s = z * kernel τ s) (hu : t = z * kernel τ t)
    (hx : 0 < s.re) (hr : s.re ≤ t.re) :
    t.im^2 ≤ (1+2*C)*s.im^2 := by
  have h₁ := (congrArg norm hs).trans (norm_mul _ _)
  have h₂ := (congrArg norm hu).trans (norm_mul _ _)
  have h₃ := mul_le_mul_of_nonneg_left (majorant ht hr) (norm_nonneg z)
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) (h₂.trans_le h₃) 2
  have hy' : s.im^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hS : ‖s‖^2 ≤ 1+s.re^2 := by rw [squared_norm]; linarith only [hy']
  have hl : (1+s.re^2) * ((‖z‖ * base τ s.re)^2 - ‖s‖^2) ≤
      C*s.im^2 * (‖z‖ * base τ s.re)^2 := by
    rw [h₁, mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (modulus ht s hb) (sq_nonneg ‖z‖)]
  have he' := deficit (le_add_of_nonneg_right (sq_nonneg _)) hS (sq_nonneg _)
    (mul_nonneg hc (sq_nonneg _)) he hl
  have h := h₄.trans he'
  rw [squared_norm,squared_norm] at h
  linarith only [h,pow_le_pow_left₀ hx.le hr 2]

lemma small_angle (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ ∀ y : ℝ, |y| < η →
      C*y^2 ≤ 1/2 ∧ (1+2*C)*y^2 < (1/4)^2 := by
  have ha : ContinuousAt (fun η : ℝ => (1+2*C)*η^2) 0 := by fun_prop
  have hl : ∀ᶠ η : ℝ in 𝓝 0, (1+2*C)*η^2 < (1/4)^2 :=
    ha.tendsto.eventually (eventually_lt_nhds (by norm_num))
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1/4 ∧ (1+2*C)*η^2 < (1/4)^2 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/4)),hl.filter_mono nhdsWithin_le_nhds] with η h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨η,h₁,h₂,h₃⟩ := he.exists
  refine ⟨η,h₁,h₂,fun y hy => ?_⟩
  have h : y^2 ≤ η^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  have h' := (mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*C by positivity)).trans_lt h₃
  exact ⟨by linarith only [h',sq_nonneg y],h'⟩

end
end MayerRatios.Sector.Tie
