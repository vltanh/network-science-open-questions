module

public import MayerRatios.SwitchTranslate
public import MayerRatios.SwitchInverse

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

variable {P : ℂ → ℂ}

open Set

def post (x v : ℝ) := (x:ℂ) + v*Complex.I

lemma continuous_post (x : ℝ) : Continuous (post x) := by unfold post; fun_prop

@[simp] lemma post_im (x v : ℝ) : (post x v).im = v := by simp [post]

@[simp] lemma post_re (x v : ℝ) : (post x v).re = x := by simp [post]

@[simp] lemma post_zero (x : ℝ) : post x 0 = x := by simp [post]

lemma upperOpen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

lemma upper_cut (r : ℝ) : upper ⊆ cut r := fun _ hz => Or.inl (ne_of_gt hz)

lemma real_inverse {κ : Fluid} {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (he : ∀ z ∈ cut r, κ.H z (P z) = 0)
    (hu : ∀ a : ℝ, 0 < a → (P a).im = 0 ∧ 0 < (P a).re) :
    activity κ x ∈ cut r ∧ P (activity κ x) = x := by
  let z := x/κ.major x
  have hz : 0 < z := div_pos hx (κ.major_pos x)
  have h : activity κ x = (z:ℂ) := by rw [activity, κ.real_value]; exact (Complex.ofReal_div ..).symm
  rw [h]
  have hh : (z:ℂ) ∈ cut r := Or.inr (by rw [Complex.ofReal_re]; linarith)
  refine ⟨hh,?_⟩
  have hf : κ.H z x = 0 := by
    rw [← h]
    exact H_activity (by rw [κ.real_value]; exact Complex.ofReal_ne_zero.mpr (κ.major_pos _).ne')
  by_contra hn
  have hl := (lead_real hz (hu z hz).1 (he _ hh)).2.2 _ hf (Ne.symm hn)
  exact hl.not_ge ((lead_real hz (Complex.ofReal_im x) hf).2.2 _ (he _ hh) hn).le

lemma image_segment {κ : Fluid} {r x v : ℝ} (hr : 0 < r) (hx : 0 < x) (hv : 0 < v)
    (ha : AnalyticOnNhd ℂ P (cut r)) (he : ∀ z ∈ cut r, κ.H z (P z) = 0)
    (hu : ∀ a : ℝ, 0 < a → (P a).im = 0 ∧ 0 < (P a).re)
    (hg : ∀ u ∈ Icc 0 v, κ.β (post x u) ≠ 0 ∧ activity κ (post x u) ∈ cut r) :
    P (activity κ (post x v)) = post x v := by
  let D := post x '' Icc 0 v
  have hp : IsPreconnected D := isPreconnected_Icc.image _ (continuous_post _).continuousOn
  have h₁ : AnalyticOnNhd ℂ (P ∘ activity κ) D := by
    rintro _ ⟨u,hu,rfl⟩
    exact (ha _ (hg _ hu).2).comp (analyticActivity (hg _ hu).1)
  have hz : (x:ℂ) ∈ D := ⟨0,left_mem_Icc.mpr hv.le,post_zero _⟩
  have hf : post x v ∈ D := ⟨v,right_mem_Icc.mpr hv.le,rfl⟩
  obtain ⟨h₀,hx'⟩ := real_inverse hr hx he hu
  have hh := localInverse (open_cut r) ha he h₀
  rw [hx'] at hh
  exact h₁.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hp hz
    (hh.mono fun _ h => h.2.2) hf

lemma advance_near {κ : Fluid} {z w : ℂ} {x : ℝ}
    (he : κ.H z w = 0) (hx : x < w.re) :
    ∀ᶠ v in 𝓝 z, ∃ u, κ.H v u = 0 ∧ x < u.re := by
  apply (show 𝓝 z ≤ map (activity κ) (𝓝 w) by
    rw [← activity_eq he]; exact open_activity (H_ne he))
  rw [Filter.mem_map]
  filter_upwards [(κ.analytic _).continuousAt.eventually_ne (H_ne he),
    (Complex.continuous_re.tendsto w).eventually (eventually_gt_nhds hx)] with u hu hv
  exact ⟨u,H_activity hu,hv⟩

/-- A boundary point above the threshold gives a competitor at a nonreal activity. -/
theorem loss (hp : 0 < p) (hp' : p ≤ 1) (hk : threshold < ratio p)
    {P : ℂ → ℂ} (ha : AnalyticOnNhd ℂ P (cut (radius (barrier 1 p))))
    (he : ∀ z ∈ cut (radius (barrier 1 p)), H 1 p z (P z) = 0)
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re) :
    ∃ z ∈ upper, ∃ w, H 1 p z w = 0 ∧ (P z).re < w.re := by
  let κ := square one_pos le_rfl hp hp'
  have hr : 0 < radius (barrier 1 p) := (activityLaw (by decide) (law_laplace κ).1).1
  obtain ⟨y,b,hy,hπ,hc,hb,ho,w,hw,hw'⟩ := highOdds hk
  let x := abscissa y b
  have hxp : 0 < x := div_pos (add_pos hc hb) (sinc_gt hy hπ)
  have hb' : admissible y b := ⟨hb.le,by positivity⟩
  have ht : κ.H (activity κ (post x y)) (x+w) = 0 := by
    have h := ((translated hp hp' hy hπ hb' ho).2 w).trans hw
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (sinc_gt hy hπ).ne')
  have hq := advance_near ht (show x < ((x:ℂ)+w).re by simpa using hw')
  have hn : κ.β (post x y) ≠ 0 :=
    (phaseJ hp hp' (by simpa using hy.le) (by simpa using hπ)).1
  have hl := (analyticActivity hn).continuousAt.tendsto.comp (continuous_post x |>.tendsto y)
  have hu := hl.eventually hq
  obtain ⟨v,⟨⟨t,ht',hv'⟩,hv⟩,hvy⟩ := ((hu.and (eventually_gt_nhds hy)).filter_mono
    (show 𝓝[<] y ≤ 𝓝 y from nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
  refine ⟨activity κ (post x v), vertical hp hp' hy hπ hc hb ho hv hvy,t,ht',?_⟩
  have h₁ : ∀ u ∈ Icc 0 v, κ.β (post x u) ≠ 0 ∧
      activity κ (post x u) ∈ cut (radius (barrier 1 p)) := by
    rintro u ⟨hu₁,hu₂⟩
    have hy' : u < y := lt_of_le_of_lt hu₂ hvy
    refine ⟨(phaseJ hp hp' (by simpa using hu₁) (by simpa using hy'.trans hπ)).1,?_⟩
    rcases hu₁.eq_or_lt with rfl|hu'
    · rw [post_zero]
      exact (real_inverse (κ := κ) hr hxp he hx).1
    exact upper_cut _ (vertical hp hp' hy hπ hc hb ho hu' hy')
  rw [image_segment (κ := κ) hr hxp hv ha he hx h₁,post_re]
  exact hv'

end
end MayerRatios.Switch
