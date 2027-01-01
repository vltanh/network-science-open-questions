module

public import CliqueSubdivisions.ForestEnvelope

/-! Concentration at the saddle parameter when the scaled surplus
dominates the logarithm of the order of the graph. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {n : ℕ} {z : ℝ} {ζ : ℕ → ℝ}

lemma remote_error_le (hn : 1 < n) (h : 131072 ≤ n*z^3/log n) :
    remoteError n z ≤ 36*exp 3/n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl : 0 < log n := log_pos hn'
  rw [le_div_iff₀ hl] at h
  have he : exp (-(n*z^3/32768)) ≤ ((n:ℝ)^4)⁻¹ := by
    rw [← exp_log (show 0 < (n:ℝ)^4 by positivity),← exp_neg,exp_le_exp, log_pow]
    push_cast
    linarith only [h]
  have hs : √(n:ℝ) ≤ n := (sqrt_le_left hp.le).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hn'.le hp.le])
  have hc : (n.choose 2:ℝ)+1 ≤ 2*(n:ℝ)^2 := by
    have hc' : (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    linarith only [hc',one_le_pow₀ hn'.le (n := 2)]
  rw [remoteError]
  calc
    _ ≤ 2*(n:ℝ)^2*(18*exp 3*n*((n:ℝ)^4)⁻¹) := by gcongr
    _ = _ := by field_simp; ring

lemma grows (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (hg.atTop_mul_atTop₀ hl).congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

lemma remote_error_limit (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop) :
    Tendsto (fun n => remoteError n (ζ n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (36*exp 3))
    (Eventually.of_forall fun _ => by unfold remoteError; positivity) ?_
  filter_upwards [eventually_gt_atTop 1,hg.eventually (eventually_ge_atTop 131072)] with n hn h
  exact remote_error_le hn h

/-- Probability with edge odds equal to the saddle parameter divided by n. -/
def probAt (n : ℕ) (z : ℝ) := z / ((n:ℝ)*(1-exp (-z))+z)

lemma prob_at (hn : 0 < n) (hz : 0 < z) :
    probAt n z = parameter z/n / (1 + parameter z/n) := by
  have h := denom_pos hz
  unfold probAt parameter
  field_simp

lemma concentration (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop) :
    TightProfiles (fun n => independent (probAt n (ζ n))) ζ := by
  intro ε hε
  have he := tendsto_exp_neg_atTop_nhds_zero.mul_const (momentCap*12 + momentCap*12)
  rw [zero_mul] at he
  obtain ⟨C,hC,hC'⟩ := ((eventually_gt_atTop 0).and (he.eventually_lt_const (half_pos hε))).exists
  refine ⟨2*C,by positivity,?_⟩
  have hh := grows hg
  have hη := (tendsto_sqrt_atTop.comp hh).const_div_atTop (2*C)
  filter_upwards [hζ,hz.eventually_lt_const (show (0:ℝ) < 1/10000 by norm_num),
    eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    (remote_error_limit hg).eventually_lt_const (half_pos hε),
    hη.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)] with n hz hz' hn hl hw ht
  have h : Small (ζ n) := ⟨hz,hz'.le⟩
  rw [prob_at hn hz]
  have hp := parameter_pos hz
  refine (finite_error hn h (w := parameter (ζ n)/n) (by positivity)
    (mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)).symm hl hC ht.le).trans ?_
  linarith only [hw,hC']

end

end CliqueSubdivisions.Forest
