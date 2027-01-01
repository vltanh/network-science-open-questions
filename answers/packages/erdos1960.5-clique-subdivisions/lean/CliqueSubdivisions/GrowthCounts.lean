module

public import CliqueSubdivisions.GrowthScales
public import CliqueSubdivisions.GrowthPoisson

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

open Real

def probability (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) :=
  Forest.probAt n (saddle D b x n)

lemma probability_mem (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) :
    probability D b x n ∈ Set.Icc (0:ℝ) 1 := probAt_mem _ _

lemma weights (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) (S : EdgeSet n) :
    0 ≤ independent (probability D b x n) S :=
  independent_nonneg (probability_mem _ _ _ _).1 (probability_mem _ _ _ _).2 S

namespace Regime

variable {D : ℕ} {b : ℕ → ℕ} (h : Regime D b)
include h

lemma decay (x : ℝ) :
    Tendsto (fun n => √(b n:ℝ) * (1 - exp (-(saddle D b x n)))) atTop (𝓝 0) := by
  have hs := h.small_sqrt.mul (h.tilt_one x)
  rw [zero_mul] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [h.saddle_pos x] with n hz
    exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)))
  filter_upwards with n
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (show 1 - exp (-(saddle D b x n)) ≤ saddle D b x n by
    linarith only [add_one_le_exp (-(saddle D b x n))]) (sqrt_nonneg _)

lemma degree_rate (x : ℝ) {n : ℕ} (hn : 0 < n) :
    degreeRates n (saddle D b x n) (D-4) =
      b n * tilt D b x n ^ D * exp (-(saddle D b x n)) := by
  have hD := h.degree
  have hf : 0 < (D.factorial:ℝ) := by positivity
  rw [degreeRates, poissonAtom, show D-4+4 = D by omega, saddle, mul_pow, h.radius_pow]
  field_simp

lemma rate_shift (x : ℝ) :
    Tendsto (fun n => (degreeRates n (saddle D b x n) (D-4) - b n) / √(b n:ℝ))
      atTop (𝓝 x) := by
  have h₁ := (h.tilt_shift x).sub (((h.tilt_one x).pow D).mul (h.decay x))
  rw [mul_zero, sub_zero] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0, h.bpos] with n hn hb
  rw [h.degree_rate x hn, eq_div_iff (sqrt_pos.mpr hb).ne']
  ring_nf
  rw [sq_sqrt hb.le]
  ring

lemma independent_limit (x : ℝ) :
    Tendsto (fun n => prob (independent (probability D b x n)) (hubs (n := n) D (b n)))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  have hh := histogram_limit _ (h.saddle_pos x) (h.saddle_zero x) (h.saddle_log x)
  have ht := poisson_tail_normal b h.large _ x (h.rate_shift x)
  have he := (hh.add ((h.degree_tail x).mul_const 2)).const_mul 2
  norm_num at he
  have hl := ht.sub he
  have hu := ht.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have ha := (h.saddle_pos x).and
    ((h.saddle_zero x).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  have hw := ha.mono fun n hn => abs_le.mp
    (Marginal.supply_error h.degree (b n) _ (weights D b x n) hn.1 hn.2.le)
  unfold probability at hw ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hw] with n hn
    linarith only [hn.1]
  filter_upwards [hw] with n hn
  linarith only [hn.2]

end Regime

end Growth

end CliqueSubdivisions
