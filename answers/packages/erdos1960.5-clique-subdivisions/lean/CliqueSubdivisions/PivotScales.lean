module

public import CliqueSubdivisions.PivotWindow

/-! Deterministic upper and lower estimates for core size and surplus at a
fixed positive time. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest

variable {n D s u : ℕ} {z η t ε : ℝ}

def baseScale (D n : ℕ) := (n:ℝ)/(factorD D n)^3

lemma base_grows (hD : 4 ≤ D) : Tendsto (baseScale D) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ((root_relative hD).atTop_mul_atTop₀ hl).congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

lemma base_pos (hn : 0 < n) (D : ℕ) : 0 < baseScale D n := by
  unfold baseScale
  have := factor_pos hn D
  positivity

structure Box (D : ℕ) (t : ℝ) (S : EdgeSet n) : Prop where
  loSize : t^2/8 * factorD D n * baseScale D n ≤ coreSize S
  hiSize : (coreSize S:ℝ) ≤ 18*t^2 * factorD D n * baseScale D n
  loSurplus : t^3/24 * baseScale D n ≤ coreSurplus S
  hiSurplus : (coreSurplus S:ℝ) ≤ 27*t^3 * baseScale D n

lemma raw_scales (hz : Small z) (hη : η ≤ 1/24) (hp : nearProfile s u n z η) :
    n*z^2/8 ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*(n*z^2) ∧
    n*z^3/24 ≤ (u:ℝ) ∧ (u:ℝ) ≤ n*z^3 := by
  have hz' := hz.pos
  have hl := Real.add_one_le_exp (-z)
  have hs : meanSize n z ≤ n*z^2 := by
    unfold meanSize
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+z by positivity)]
  have he : 1/2 ≤ Real.exp (-z) := by linarith only [hl,hz.small]
  have hu := (Histogram.high_means n z).2.nonneg fun i =>
    mul_nonneg (by positivity) (Histogram.degree_nonneg n hz' i)
  norm_num [poissonAtom] at hu
  have h₂ := mul_le_mul_of_nonneg_right hη (show 0 ≤ n*z^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hη (show 0 ≤ n*z^3 by positivity)
  obtain ⟨hs',hu'⟩ := mean_sizes hz n
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hp.2.2.2.1
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hp.2.2.2.2
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ n*z^3 by positivity)
  refine ⟨by linarith only [hs',hs₁,h₂,show 0 ≤ n*z^2 by positivity],
    by linarith only [hs,hs₂,h₂,show 0 ≤ n*z^2 by positivity],
    by linarith only [hu,hu₁,h₃,hh],
    by linarith only [hu',hu₂,h₃,show 0 ≤ n*z^3 by positivity]⟩

lemma box_of_near {S : EdgeSet n} (hn : 0 < n) (hz : Small z) (ht : 0 < t)
    (hl : t ≤ z*factorD D n) (hh : z*factorD D n ≤ 3*t)
    (hη : η ≤ 1/24) (hp : nearProfile (coreSize S) (coreSurplus S) n z η) : Box D t S := by
  have hf := factor_pos hn D
  have hb := base_pos hn D
  obtain ⟨hs₁,hs₂,hu₁,hu₂⟩ := raw_scales hz hη hp
  have he₂ : (z*factorD D n)^2 * factorD D n * baseScale D n = n*z^2 := by
    unfold baseScale
    field_simp
  have he₃ : (z*factorD D n)^3 * baseScale D n = n*z^3 := by
    unfold baseScale
    field_simp
  rw [← he₂] at hs₁ hs₂
  rw [← he₃] at hu₁ hu₂
  have hz' := hz.pos
  constructor
  · refine le_trans ?_ hs₁
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    gcongr
  · refine le_trans hs₂ ?_
    calc
      _ ≤ 2*((3*t)^2 * factorD D n * baseScale D n) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ hu₁
    rw [div_mul_eq_mul_div]
    gcongr
  refine le_trans hu₂ ?_
  calc
    _ ≤ (3*t)^3 * baseScale D n := by gcongr
    _ = _ := by ring

lemma box_high (hD : 4 ≤ D) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, prob (independent (edgeProb n D t))
      (fun S : EdgeSet n => ¬ Box D t S) ≤ ε := by
  let ζ := fun n => solve (excess n D t)
  obtain ⟨hζ,hz,hfit,he⟩ := scale_solve hD ht
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3/Real.log n) atTop atTop := by
    apply ((hfit.pow 3).pos_mul_atTop (by positivity) (root_relative hD)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := factor_pos hn D
    change (ζ n*factorD D n)^3 * _ = _
    field_simp
  obtain ⟨C,hC,hC'⟩ := concentration hζ hz hg ε hε
  have hη := (Real.tendsto_sqrt_atTop.comp (grows hg)).const_div_atTop C
  filter_upwards [hζ,he,hC',eventually_gt_atTop 0,
    hz.eventually_lt_const (show (0:ℝ) < 1/10000 by norm_num),
    hfit.eventually_const_lt (show t < 2*t by linarith),
    hfit.eventually_lt_const (show 2*t < 3*t by linarith),
    hη.eventually_lt_const (show (0:ℝ) < 1/24 by norm_num)]
    with n hz' he' h' hn hz'' hl hh hη'
  rw [fit_probability hn hz' he'] at h'
  refine le_trans (prob_mono (edge_nonneg _ _ _) ?_) h'
  intro S hs hp
  exact hs (box_of_near hn ⟨hz',hz''.le⟩ ht hl.le hh.le hη'.le hp)

end

end CliqueSubdivisions.Pivot
