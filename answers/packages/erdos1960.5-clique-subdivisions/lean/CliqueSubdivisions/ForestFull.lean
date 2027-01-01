module

public import CliqueSubdivisions.FreeLow
public import CliqueSubdivisions.ForestUpper
public import CliqueSubdivisions.BareProfile

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Forest


open Real Simplicity

variable {ζ : ℕ → ℝ}

lemma remote_limit (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop) :
    Tendsto (fun n => let w := parameter (ζ n)/n
      prob (independent (w/(1+w))) (fun S : EdgeSet n => ¬centered w (ζ n) S))
        atTop (𝓝 0) := by
  have ht := (low_remote ζ hζ hz hg).add (high_remote ζ hζ hz hg)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hζ] with n hn
  let z := ζ n
  let w := parameter z/n
  change (∑ m ∈ range (n.choose 2+1),
      if radius w m < 49*z/100 then strip n m w 0 else 0) +
    (∑ m ∈ range (n.choose 2+1),
      if 49*z/100 ≤ radius w m ∧ ¬ Central z (radius w m)
      then strip n m w 0 else 0) =
      prob (independent (w/(1+w))) (fun S : EdgeSet n => ¬centered w z S)
  rw [← sum_add_distrib,prob,sum_by_size]
  apply sum_congr rfl
  intro m _
  have ha : (∑ S : EdgeSet n with size S = m,
      @ite ℝ (¬centered w z S) (Classical.propDecidable _) (independent (w/(1+w)) S) 0) =
      if ¬ Central z (radius w m) then strip n m w 0 else 0 := by
    split
    · rename_i h
      conv_rhs => rw [strip, ← sum_filter]
      exact sum_congr rfl fun S hs => by
        simp [centered,(mem_filter.mp hs).2,h,tilted]
    rename_i h
    exact sum_eq_zero fun S hs => ite_eq_right (by rw [centered,(mem_filter.mp hs).2]; exact h)
  refine Eq.trans ?_ ha.symm
  by_cases hl : radius w m < 49*z/100
  · have hh : ¬ Central z (radius w m) :=
      fun hc => by change 0 < z at hn; linarith only [hn,hc.1,hl]
    simp [hl,hh,not_le.mpr hl]
  simp [hl,le_of_not_gt hl]

/-- Core size and surplus concentrate as soon as the scaled surplus diverges.
See `lem:forest-tight`. -/
theorem concentration_full (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop) :
    TightProfiles (fun n => independent (probAt n (ζ n))) ζ := by
  intro ε hε
  have he := tendsto_exp_neg_atTop_nhds_zero.mul_const (momentCap*12 + momentCap*12)
  rw [zero_mul] at he
  obtain ⟨C,hC,hC'⟩ := ((eventually_gt_atTop 0).and (he.eventually_lt_const (half_pos hε))).exists
  refine ⟨2*C,by positivity,?_⟩
  have hη := (tendsto_sqrt_atTop.comp hg).const_div_atTop (2*C)
  filter_upwards [hζ,hz.eventually_lt_const (show (0:ℝ) < 1/10000 by norm_num),
    eventually_gt_atTop 0,hg.eventually (eventually_ge_atTop 1),
    (remote_limit hζ hz hg).eventually_lt_const (half_pos hε),
    hη.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)] with n hz hz' hn hl hw ht
  have h : Small (ζ n) := ⟨hz,hz'.le⟩
  rw [prob_at hn hz]
  have hp := parameter_pos hz
  refine (finite_error_of_remote hn h (w := parameter (ζ n)/n) (by positivity)
    (mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)).symm hl hC ht.le hw.le).trans ?_
  linarith only [hC']

end Forest

namespace Bare

/-- In either graph model the same saddle parameter controls both core statistics.
See `lem:core-statistics`. -/
theorem profiles (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    TightProfiles w z :=
  full_profiles (fun _ => Forest.concentration_full) z w hz hs hg hw

end Bare
end CliqueSubdivisions
