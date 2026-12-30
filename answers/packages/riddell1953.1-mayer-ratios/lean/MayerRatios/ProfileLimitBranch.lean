module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.TaylorSeries
public import MayerRatios.FrontFullAnalytic
public import MayerRatios.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace MayerRatios.Profile.Domain

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {R : ℝ}

/-- The angular domain in physical activity units. -/
def lens (R : ℝ) := {z : ℂ | ‖z‖ < R * (1 + (1+z.re/‖z‖)/2^35)}

lemma inside (hR : 0 < R) : ball (0:ℂ) R ⊆ lens R := by
  intro z hz
  have h : -(1:ℝ) ≤ z.re / ‖z‖ := by
    by_cases he : z = 0
    · simp [he]
    rw [le_div_iff₀ (norm_pos_iff.mpr he),neg_one_mul]
    exact (abs_le.mp (Complex.abs_re_le_norm z)).1
  exact (mem_ball_zero_iff.mp hz).trans_le (le_mul_of_one_le_right hR.le
    (le_add_of_nonneg_right (div_nonneg (by linarith) (by norm_num))))

lemma origin (hR : 0 < R) : 0 ∈ lens R := inside hR (mem_ball_self hR)

lemma opened (hR : 0 < R) : IsOpen (lens R) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z = 0
  · subst z
    exact mem_of_superset (ball_mem_nhds (0:ℂ) hR) (inside hR)
  have hc : ContinuousAt (fun y : ℂ => R * (1 + (1+y.re/‖y‖)/2^35)) z := by
    fun_prop (disch := exact norm_ne_zero_iff.mpr h)
  exact continuous_norm.continuousAt.eventually_lt hc hz

lemma simple (hR : 0 < R) : IsSimplyConnected (lens R) := by
  have hstar : StarConvex ℝ (0:ℂ) (lens R) := by
    intro z hz s t hs ht hst
    rw [smul_zero,zero_add,Complex.real_smul]
    rcases ht.eq_or_lt with he|hp
    · rw [← he,Complex.ofReal_zero,zero_mul]
      exact origin hR
    change ‖(t:ℂ)*z‖ < R * (1 + (1+((t:ℂ)*z).re/‖(t:ℂ)*z‖)/2^35)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,Complex.re_ofReal_mul,
      mul_div_mul_left _ _ hp.ne']
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : t ≤ 1)).trans_lt hz
  let _ := hstar.contractibleSpace ⟨0,origin hR⟩
  exact SimplyConnectedSpace.ofContractible _

private lemma local_branch {F g : ℂ → ℂ}
    (hR : 0 < R) (hF : Differentiable ℂ F) (hc : ContinuousOn g (lens R))
    (he : Set.EqOn (Complex.exp ∘ g) F (lens R)) :
    DifferentiableOn ℂ g (lens R) := by
  intro z hz
  have ho := (opened hR).mem_nhds hz
  have hn : F z ≠ 0 := by rw [← he hz]; exact Complex.exp_ne_zero _
  have hm : F z / F z ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hd := (((hF z).div_const (F z)).clog hm).add_const (g z)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  have ht := (Complex.continuous_im.tendsto _).comp ((hc.continuousAt ho).sub_const (g z))
  rw [sub_self,Complex.zero_im] at ht
  filter_upwards [ho,ht.eventually (eventually_gt_nhds (neg_lt_zero.mpr Real.pi_pos)),
    ht.eventually (eventually_lt_nhds Real.pi_pos)] with w hw hl hr
  rw [← he hw,← he hz,Function.comp_apply,Function.comp_apply,← Complex.exp_sub,
    Complex.log_exp hl hr.le,sub_add_cancel]

private lemma branch {F : ℂ → ℂ} (hR : 0 < R) (hF : Differentiable ℂ F) (h₀ : F 0 = 1)
    (hn : ∀ z ∈ lens R, F z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (lens R) ∧ g 0 = 0 ∧ ∀ z ∈ lens R,
      F z = Complex.exp (g z) := by
  obtain ⟨g,hc,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp (simple hR) (opened hR)
    hF.continuous.continuousOn (by rintro ⟨z,hz,he⟩; exact hn z hz he)
  refine ⟨fun z => g z - g 0,(local_branch hR hF hc he).sub_const _,sub_self _,?_⟩
  intro z hz
  have e : Complex.exp (g 0) = 1 := (he (origin hR)).trans h₀
  rw [Complex.exp_sub,e,div_one]
  exact (he hz).symm

/-- The normalized logarithm is determined on the interior disk by its Taylor coefficients. -/
lemma normalized {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : 0 < volume.real A)
    (hn : ∀ z ∈ lens (radius f), gasSum f A z ≠ 0) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (lens (radius f)) ∧ p 0 = 0 ∧
      (∀ z ∈ lens (radius f), gasSum f A z = Complex.exp ((volume.real A : ℂ) * p z)) ∧
      (∀ z ∈ lens (radius f), (p z).re ≤ ‖z‖) ∧
      ∀ z ∈ ball (0:ℂ) (radius f), p z = clusterSum f A z / (volume.real A : ℂ) := by
  have hV := (ENNReal.toReal_pos_iff.mp hv).2.ne
  have hR := (activityLaw hd hf).1
  have ho := (opened hR).mem_nhds (origin hR)
  obtain ⟨hF,h₀,hb⟩ := Zeros.entire_region hf ha hV
  obtain ⟨g,hg,hg₀,he⟩ := branch hR hF h₀ hn
  refine ⟨fun z => g z / (volume.real A : ℂ),hg.div_const _,by simp [hg₀],?_,?_,?_⟩
  · intro z hz
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
    exact he z hz
  · intro z hz
    have h := hb z
    rw [he z hz,Complex.norm_exp,Real.exp_le_exp] at h
    rw [Complex.div_ofReal_re,div_le_iff₀' hv]
    exact h
  intro z hz
  have hc := Front.Full.log_coeff hd hf ha hV
    (hg.analyticOnNhd (opened hR) _ (origin hR)) hg₀ (eventually_of_mem ho he)
  dsimp only
  congr 1
  rw [← Complex.taylorSeries_eq_on_ball' hz (hg.mono (inside hR)),clusterSum]
  exact tsum_congr fun n => by rw [hc n,div_eq_inv_mul,sub_zero]

end
end MayerRatios.Profile.Domain
