module

public import MayerRatios.BarrierDensity
public import MayerRatios.SwitchCountMap
public import MayerRatios.SwitchCountLimit

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

namespace Counting

open Metric

variable {P : ℂ → ℂ} {s t u v : ℂ} {κ : Fluid}

lemma upper_ne_zero (hs : s ∈ upper) : s ≠ 0 := by
  rintro rfl
  simp [upper] at hs

lemma at_leader (hl : κ.Laplace) (hs : s ∈ upper) (h₀ : κ.Leads s u) :
    ∀ᶠ L : ℝ in atTop, κ.Z L s ≠ 0 := by
  obtain ⟨_,r,h,h'⟩ := dominant hl (upper_ne_zero hs) h₀
  exact h'.mono fun _ hx => hx _ (mem_ball_self h)

lemma leader_rate (hl : κ.Laplace) (hs : s ∈ upper) (h₀ : κ.Leads s u)
    {w : ℂ} (hw : chart s t w ∈ upper) (h₁ : κ.Leads (chart s t w) v) :
    Tendsto (fun L : ℝ => Real.log ‖scaled (κ.Z L) s t w‖ / L) atTop (𝓝 (v.re - u.re)) := by
  have h := (dominant hl (upper_ne_zero hw) h₁).1.sub (dominant hl (upper_ne_zero hs) h₀).1
  refine h.congr' ?_
  filter_upwards [at_leader hl hs h₀,at_leader hl hw h₁] with L hL hL'
  simp only [scaled,norm_div,Real.log_div (norm_ne_zero_iff.mpr hL')
    (norm_ne_zero_iff.mpr hL),sub_div]

lemma near_rate (hl : κ.Laplace) (hs : s ∈ upper) (h₀ : κ.Leads s (P s))
    (ha : AnalyticOnNhd ℂ P upper) (hP : ∀ z ∈ upper, κ.H z (P z) = 0) :
    ∀ᶠ x : ℝ in 𝓝 0, Tendsto (fun L : ℝ => Real.log ‖scaled (κ.Z L) s t x‖ / L)
      atTop (𝓝 (profile P s t x).re) := by
  have ho : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  have h : Tendsto (fun x : ℝ => chart s t x) (𝓝 0) (𝓝 s) := by
    simpa only [Complex.ofReal_zero,chart_zero,Function.comp_def] using
      ((chart_cont s t).comp Complex.continuous_ofReal).tendsto 0
  filter_upwards [h.eventually (leader_local ho ha hP hs h₀)] with x hx
  exact leader_rate hl hs h₀ hx.1 hx.2

lemma zero_free (hl : κ.Laplace) (hs : s ∈ upper) (h₀ : κ.Leads s u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ w : ℂ, ‖w‖ < δ → scaled (κ.Z L) s t w ≠ 0 := by
  obtain ⟨_,r,hr,hv⟩ := dominant hl (upper_ne_zero hs) h₀
  have h : Tendsto (chart s t) (𝓝 0) (𝓝 s) := by
    simpa only [chart_zero] using (chart_cont s t).tendsto 0
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (h.eventually (ball_mem_nhds s hr))
  refine ⟨δ,hδ,hv.mono fun L hL w hw => div_ne_zero (hL _ (hb ?_)) (hL _ (mem_ball_self hr))⟩
  simpa only [dist_zero_right] using hw

end Counting

open Counting Metric

variable {y b p : ℝ} {s t : ℂ}

/-- Local counting near a change of simple dominant root in the open upper half-plane. -/
theorem localCount {κ : Fluid} {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P upper) (hP : ∀ z ∈ upper, κ.H z (P z) = 0)
    (hs : s ∈ upper) (ht : t ∈ upper)
    (hd : ∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper)
    (h₀ : κ.Leads s (P s)) {v : ℂ} (h₁ : κ.Leads t v) (hb : (P t).re < v.re) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upper ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (κ.Z L) K (η*L) := by
  obtain ⟨hf,hl⟩ := law_laplace κ
  have hne : t-s ≠ 0 := by
    intro he
    obtain rfl := sub_eq_zero.mp he
    exact hb.asymm (h₀.2.2 v h₁.1 (fun he => hb.ne' (congrArg Complex.re he)))
  refine ⟨window s t,(isCompact_closedBall _ _).image (chart_cont s t),?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hd _ (mem_closedBall_zero_iff.mp hw)
  obtain ⟨δ,hδ,hfree⟩ := zero_free (t := t) hl hs h₀
  let D := |(P s).re|+1
  let C := ‖s‖+‖t-s‖*6+D
  have hc : 0 < C := by unfold C D; positivity
  have hD : -D < (P s).re := by unfold D; linarith only [neg_abs_le (P s).re]
  have hlow := (dominant hl (upper_ne_zero hs) h₀).1.eventually (lt_mem_nhds hD)
  by_contra hneg
  have hex (j : ℕ) : ∃ L : ℝ, (j:ℝ) ≤ L ∧ 0 < L ∧ κ.Z L t ≠ 0 ∧ κ.Z L s ≠ 0 ∧
      (∀ w : ℂ, ‖w‖ < δ → Counting.scaled (κ.Z L) s t w ≠ 0) ∧
      Nonempty (Removal (Counting.scaled (κ.Z L) s t) 2 (C*L)) ∧
      ¬ zerosAtLeast (κ.Z L) (window s t) ((1/((j:ℝ)+1))*L) := by
    have ho : ∃ᶠ L : ℝ in atTop, ¬ zerosAtLeast (κ.Z L) (window s t) ((1/((j:ℝ)+1))*L) := by
      intro he
      exact hneg ⟨1/((j:ℝ)+1),by positivity,he.mono fun _ h' => not_not.mp h'⟩
    obtain ⟨L,hn,hj,hL,hzt,hzs,hfree',hd'⟩ := (ho.and_eventually
      ((eventually_ge_atTop (j:ℝ)).and ((eventually_gt_atTop 0).and ((at_leader hl ht h₁).and
        ((at_leader hl hs h₀).and (hfree.and hlow)))))).exists
    exact ⟨L,hj,hL,hzt,hzs,hfree',Counting.extract hf hL hzs hd',hn⟩
  choose L hj hL hzt hzs hfree' hrem hK using hex
  have hlt : Tendsto L atTop atTop := tendsto_atTop_mono hj tendsto_natCast_atTop_atTop
  let R := fun j => (hrem j).some
  have hk : Tendsto (fun j => ((R j).k:ℝ) / L j) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (hL j).le) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [div_le_iff₀ (hL _)]
    exact le_of_not_gt fun hs' => hK j (transfer hne (hzs j) (R j) hs'.le)
  refine sparse (F := fun j => Counting.scaled (κ.Z (L j)) s t) (Q := profile P s t)
    (w := 1) (b := v.re - (P s).re) hδ hc hL hfree'
    (profile_analytic ha hd) ?_ (by norm_num) (by simp) ?_ ?_ ?_ R hk
  · filter_upwards [near_rate (t := t) hl hs h₀ ha hP] with x hx
    exact hx.comp hlt
  · rw [profile,chart_one,Complex.sub_re]
    exact sub_lt_sub_right hb _
  · intro j
    rw [Counting.scaled,chart_one]
    exact div_ne_zero (hzt j) (hzs j)
  · exact (leader_rate (w := 1) (t := t) (v := v) hl hs h₀
      (by simpa using ht) (by simpa using h₁)).comp hlt

end
end MayerRatios.Switch
