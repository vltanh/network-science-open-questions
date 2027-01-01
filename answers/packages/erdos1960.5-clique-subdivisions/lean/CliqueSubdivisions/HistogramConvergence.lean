module

public import CliqueSubdivisions.HistogramMeans

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {n s u : ℕ} {ζ η : ℝ}

def comparisonError (n : ℕ) (ζ η : ℝ) :=
  32 / (n * ζ^3) + 64 * ζ + 32 * 256^2 * (n * ζ^4 * tolerance n η ^ 2) +
    Real.sqrt (8192 * (n * ζ^4 * tolerance n η ^ 2)) + 4 * ζ^4

lemma comparison_nonneg (n : ℕ) (hζ : 0 < ζ) (η : ℝ) : 0 ≤ comparisonError n ζ η := by
  unfold comparisonError
  positivity

lemma full_bound (hn : 0 < n) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (ht : tolerance n η ≤ 1/4)
    (hp : nearProfile s u n ζ η) :
    variation (completeMass s u u) (poissonSequence (degreeRates n ζ)) ≤
      comparisonError n ζ η := by
  have hu := hp.1
  have hR := hu.trans hp.2.1
  rw [← (histogram_cutoff s n u hu hR).2]
  have h := complete_variation (degree_nonneg n hζ) (degree_summable n ζ) n hu
  have hv := histogram_profile n s n u ζ (tolerance n η) hn hu hζ hζ'
    (tolerance_nonneg n η) ht (fit_profile hn hζ hζ' hp)
  exact h.trans (add_le_add hv (omitted_rate n hζ hζ'))

lemma tolerance_limit {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => tolerance n (η n)) atTop (𝓝 0) := by
  have h := (hη.max (tendsto_natCast_atTop_atTop.const_div_atTop 1)).const_mul 64
  rw [max_self, mul_zero] at h
  exact h

private lemma weighted_tolerance {ζ η : ℕ → ℝ} (hzeta : Tendsto ζ atTop (𝓝 0))
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * η n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * tolerance n (η n) ^ 2) atTop (𝓝 0) := by
  have h := (hsmall.add ((hzeta.pow 4).div_atTop tendsto_natCast_atTop_atTop)).const_mul
    (64^2:ℝ)
  rw [add_zero, mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (max (η n) (1/(n:ℝ)))^2 ≤ η n ^ 2 + (1/(n:ℝ))^2 := by
    rcases le_total (η n) (1/(n:ℝ)) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [tolerance, mul_pow, ← mul_assoc, mul_comm _ (64^2 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ) * ζ n ^ 4 by positivity)).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

lemma comparison_limit {ζ η : ℕ → ℝ} (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * η n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => comparisonError n (ζ n) (η n)) atTop (𝓝 0) := by
  have ht := weighted_tolerance hzeta hsmall
  have h := ((((hlarge.const_div_atTop 32).add (hzeta.const_mul 64)).add
    (ht.const_mul (32*256^2))).add (ht.const_mul 8192).sqrt).add ((hzeta.pow 4).const_mul 4)
  norm_num at h
  convert h using 1
  funext n
  unfold comparisonError
  norm_num

end Histogram

theorem full_histogram (s u : ℕ → ℕ) (ζ η : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, 0 < ζ n ∧ nearProfile (s n) (u n) n (ζ n) (η n))
    (hzeta : Tendsto ζ atTop (𝓝 0)) (heta : Tendsto η atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * η n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (completeMass (s n) (u n) (u n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by
  have ht := Histogram.tolerance_limit heta
  have he := Histogram.comparison_limit hzeta hlarge hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => Histogram.variation_nonneg _ _
  filter_upwards [hprof, eventually_gt_atTop 0,
    hzeta.eventually_lt_const (show (0:ℝ)<1/32 by norm_num),
    ht.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n hfit hn hζ' hδ
  exact Histogram.full_bound hn hfit.1 hζ'.le hδ.le hfit.2

end

end CliqueSubdivisions
