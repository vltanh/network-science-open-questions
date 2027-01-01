module

public import CliqueSubdivisions.BareProbability

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest

lemma band_eventually {z : ℕ → ℝ} (hz : ∀ᶠ n in atTop, 0 < z n)
    (hs : Tendsto z atTop (𝓝 0)) (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    ∀ᶠ n in atTop, Band n (z n) := by
  have h := Real.tendsto_sqrt_atTop.comp hg
  filter_upwards [eventually_ge_atTop 2,hz,h.eventually (eventually_ge_atTop 2),
    hs.eventually_le_const (by norm_num : (0:ℝ)<1/20000)] with n hn hp hl hx
  exact ⟨hn,hp,by linarith only [hx],hl⟩

private lemma side_tight {z x d : ℕ → ℝ}
    (hcore : ∀ ζ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ζ n) →
      Tendsto ζ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / d n) atTop atTop →
      TightProfiles (fun n => independent (probAt n (ζ n))) ζ)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3 / d n) atTop atTop)
    (hx : ∀ᶠ n in atTop, z n/2 ≤ x n ∧ x n ≤ 2*z n) :
    TightProfiles (fun n => independent (probAt n (x n))) x := by
  have hp : ∀ᶠ n in atTop, 0 < x n :=
    (hz.and hx).mono fun _ h => (half_pos h.1).trans_le h.2.1
  apply hcore x hp
  · have h := hs.const_mul 2
    rw [mul_zero] at h
    exact squeeze_zero' (hp.mono fun _ he => he.le) (hx.mono fun _ he => he.2) h
  refine tendsto_atTop_mono' _
    ?_ (hg.atTop_div_const (by norm_num : (0:ℝ)<8))
  filter_upwards [hd,hz,hx] with n hu hv hw
  have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hv).le hw.1 3)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith only [hj]) hu.le

private lemma side_error {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, 0 < x n)
    (ht : TightProfiles (fun n => independent (probAt n (x n))) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K ≥ C, ∀ᶠ n in atTop, error n (x n) K ≤ ε := by
  obtain ⟨C,hC,hf⟩ := ht ε hε
  refine ⟨C,hC,fun K hK => ?_⟩
  filter_upwards [hx,hf] with n hp he
  exact le_trans (prob_mono (prob_nonnegative _ _)
    fun _ hn hs => hn (fits_mono hp hK hs)) he

private lemma transfer {z d : ℕ → ℝ} {w : ∀ n, EdgeSet n → ℝ}
    (hcore : ∀ ζ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ζ n) →
      Tendsto ζ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / d n) atTop atTop →
      TightProfiles (fun n => independent (probAt n (ζ n))) ζ)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3 / d n) atTop atTop)
    (hl : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) : TightProfiles w z := by
  intro ε hε
  have hb := band_eventually hz hs hl
  have he := side_tight (x := fun n => lowerZ n (z n)) hcore hd hz hs hg
    (hb.mono fun _ h => ⟨h.lower,h.lower_lt.le.trans (by linarith only [h.pos])⟩)
  have hf := side_tight (x := fun n => upperZ n (z n)) hcore hd hz hs hg
    (hb.mono fun _ h => ⟨by linarith only [h.lt_upper,h.pos],h.upper⟩)
  have hp : 0 < ε/4 := by positivity
  obtain ⟨C,hC,hC'⟩ := side_error (hb.mono fun _ h => h.lower_pos) he hp
  obtain ⟨K,hK,hK'⟩ := side_error (hb.mono fun _ h => h.right_small.pos) hf hp
  have hη := (Real.tendsto_sqrt_atTop.comp hl).const_div_atTop (32*(C+K)+4)
  refine ⟨32*(C+K)+4,by positivity,?_⟩
  filter_upwards [hb,hw,hC' _ (le_add_of_nonneg_right hK.le),hK' _ (le_add_of_nonneg_left hC.le),
    hη.eventually_le_const (show (0:ℝ) < 1/8 by norm_num),
    hs.eventually_le_const (show 0 < ε/4096 by positivity)] with n hn h₀ h₁ h₂ h₃ h₄
  refine (profile_bound hn h₀ (show 0 ≤ C+K by positivity) h₃).trans ?_
  linarith only [h₁,h₂,h₄]

theorem full_profiles
    (hcore : ∀ ζ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ζ n) →
      Tendsto ζ atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop →
      TightProfiles (fun n => independent (Forest.probAt n (ζ n))) ζ)
    (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    TightProfiles w z := by
  apply transfer (d := fun _ => 1) ?_ (Eventually.of_forall fun _ => zero_lt_one) hz hs ?_ hg hw
  · intro ζ hp hx hy
    exact hcore ζ hp hx (by simpa only [div_one] using hy)
  simpa only [div_one] using hg

theorem bare_profiles (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3 / Real.log n) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    TightProfiles w z := by
  exact transfer (d := fun n => Real.log n) core_concentration
    ((eventually_gt_atTop 1).mono fun _ hn => Real.log_pos (by exact_mod_cast hn))
    hz hs hg (grows hg) hw

theorem histogram_of_profiles (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by
  let v (n : ℕ) : EdgeSet n → ℝ := if Law (w n) then w n else independent 0
  have hv (n : ℕ) : Law (v n) := by
    unfold v
    split
    · assumption
    exact independent_law _ ⟨le_rfl,zero_le_one⟩
  have he : ∀ᶠ n in atTop, v n = w n := by
    filter_upwards [band_eventually hz hs hg,hw] with n hn h
    exact ite_eq_left (h.law hn)
  have ht : TightProfiles v z := by
    intro ε hε
    obtain ⟨C,hC,hC'⟩ := hp ε hε
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hC'] with n hn hh
    rwa [hn]
  have h₀ := fun n => (hv n).nonneg
  have h₁ := fun n => (hv n).total
  have h₂ := fun n => (hv n).card
  have hcomparison := simplicity_of_tightness v z h₀ h₁ h₂ hz hs hg ht
  apply (core_histogram_limit v z h₀ h₁ hz hs hg ht hcomparison).congr'
  filter_upwards [he] with n hn
  rw [hn]

theorem bare_histogram (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3 / Real.log n) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by
  exact histogram_of_profiles z w hz hs (grows hg) hw (bare_profiles z w hz hs hg hw)

end

end CliqueSubdivisions.Bare
