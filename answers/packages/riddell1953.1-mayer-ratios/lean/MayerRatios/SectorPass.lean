module

public import MayerRatios.SectorDefs
public import MayerRatios.BarrierOverPhase

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory Metric Barrier.Over
open scoped Classical
noncomputable section

namespace Passage

/-- The limiting activity turns the small pressure branch into the left half-plane. -/
lemma select {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∃ r y c : ℝ, 0 < r ∧ r < 1/2 ∧ r < ε*(1-r) ∧ 0 < c ∧ D h (axis y) ≠ 0 ∧
      let ξ := (1+axis c) / (D h (axis y)/2)
      ‖ξ-1‖ < r ∧ ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 2*r → 1 ≠ ξ * (D h w/2) := by
  obtain ⟨s,hs,hs',hsε,W,hL,hR⟩ := common_disk hh he
  obtain ⟨d,hd,hW⟩ := Metric.eventually_nhds_iff.mp hL
  let r := min s (d/4)
  have hr : 0 < r := lt_min hs (by positivity)
  have hrs : r ≤ s := min_le_left _ _
  have hrd : 2*r < d := by
    have : r ≤ d/4 := min_le_right _ _
    linarith
  have hrε : r < ε*(1-r) := (hrs.trans_lt hsε).trans
    (mul_lt_mul_of_pos_left (by linarith) he)
  have hA : ∀ z ∈ ball (1/2 : ℂ) (r/2), AnalyticAt ℂ W (0,z) := by
    intro z hz
    exact (hR (by simpa using hs : ‖(0:ℂ)‖ < s)
      (ball_subset_ball (by linarith : r/2 ≤ s) hz)).1
  obtain ⟨y,c,hc,hD,hz,hneg⟩ := direction hh (half_pos hr) hL hA
  let z := rotate (g h 0 (axis y)) c
  have hz' : ‖z-1/2‖ < r/2 := by rw [← dist_eq_norm]; exact hz
  have hzξ : (1+axis c) / (D h (axis y)/2) = 2*z := by
    simp only [z, rotate, g, axis, zero_mul, add_zero, div_eq_mul_inv, mul_inv_rev,
      inv_inv]
    ring
  refine ⟨r,y,c,hr,hrs.trans_lt hs',hrε,hc,hD,?_⟩
  dsimp only
  rw [hzξ]
  constructor
  · rw [show 2*z-1 = 2*(z-1/2) by ring,norm_mul]
    norm_num
    linarith
  intro w hw hw' hwz
  have heq : 1 = z * D h w := hwz.trans (by ring)
  have hne : D h w ≠ 0 := by
    intro h0
    simp [h0] at heq
  have hg : g h 0 w = z := by
    simp only [g,zero_mul,add_zero]
    exact (div_eq_iff hne).mpr heq
  have hwW := hW (y := w) (by rw [dist_zero_right]; exact hw'.trans_lt hrd)
  rw [hg] at hwW
  exact (not_lt.mpr hw) (hwW ▸ (show (W (0,z)).re < 0 from hneg))

/-- Separation from the closed half disk is uniform in the reciprocal scale,
the activity and the additive error in the tilted transform. -/
lemma separate {h r : ℝ} {ξ : ℂ}
    (hs : ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 2*r → 1 ≠ ξ * (D h w/2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t z e w : ℂ}, ‖t‖ < δ → ‖z-ξ‖ < δ → ‖e‖ < δ →
      0 ≤ w.re → ‖w‖ ≤ 2*r → 1 + w*t ≠ z * (D h w/2 + e) := by
  let K := closedBall (0 : ℂ) (2*r) ∩ {w | 0 ≤ w.re}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  let P := fun (x : ℂ × ℂ × ℂ) (w : ℂ) =>
    1 + w*x.1 ≠ x.2.1 * (D h w/2 + x.2.2)
  have he : ∀ᶠ x : ℂ × ℂ × ℂ in 𝓝 (0,ξ,0), ∀ w ∈ K, P x w := by
    apply hK.eventually_forall_of_forall_eventually
    rintro w ⟨hw,hw'⟩
    have hc : Continuous (D h) := continuous_iff_continuousAt.mpr fun z =>
      (D_analytic h z).continuousAt
    have hu : Continuous (fun x : (ℂ × ℂ × ℂ) × ℂ =>
        1 + x.2*x.1.1 - x.1.2.1 * (D h x.2/2 + x.1.2.2)) := by fun_prop
    have hn := hs w hw' (by simpa [mem_closedBall] using hw)
    filter_upwards [(hu.tendsto ((0,ξ,0),w)).eventually_ne (b₂ := 0)
      (by simpa using sub_ne_zero.mpr hn)] with x hx
    exact sub_ne_zero.mp hx
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro t z e w ht hz he' hw hw'
  refine hp (y := (t,z,e)) ?_ w ⟨?_,hw⟩
  · rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨by rwa [dist_zero_right], by rwa [dist_eq_norm], by rwa [dist_zero_right]⟩
  · simpa [mem_closedBall] using hw'

/-- A translate on the imaginary axis reaches each prescribed neighbourhood
of the limiting activity for all sufficiently large scales. -/
lemma approach {h y c : ℝ} {τ : ℝ → Measure ℝ} (hb : Balanced h τ)
    (hc : 0 < c) (hd : D h (axis y) ≠ 0) {p : ℂ → Prop}
    (hp : ∀ᶠ z in 𝓝 ((1+axis c) / (D h (axis y)/2)), p z) :
    ∀ᶠ X : ℝ in atTop, ∃ v : ℝ, tilt (τ X) X (axis v) ≠ 0 ∧
      p ((1+axis v / X) / tilt (τ X) X (axis v)) := by
  let den := fun x : (ℝ × ℝ × ℂ × ℂ) × ℂ => combined h y x.1.2.2 / 2 + x.2
  let ctr := (((0:ℝ),c,(1:ℂ),(1:ℂ)),(0:ℂ))
  have hd' : den ctr = D h (axis y)/2 := by simp only [den,ctr,add_zero,combined_one]; rfl
  have hn : den ctr ≠ 0 := hd'.trans_ne (div_ne_zero hd (by norm_num))
  have hdcont : Continuous den := by unfold den combined; fun_prop
  have hu : ContinuousAt (fun x => (1+axis x.1.2.1) / den x) ctr := by
    apply ContinuousAt.div _ hdcont.continuousAt hn
    unfold axis
    fun_prop
  let S : Set ((ℝ × ℝ × ℂ × ℂ) × ℂ) :=
    {x | ‖x.1.2.1‖ < c+1 ∧ den x ≠ 0 ∧ p ((1+axis x.1.2.1) / den x)}
  have hs : S ∈ 𝓝 ctr := by
    have hs₁ : ∀ᶠ x in 𝓝 ctr, ‖x.1.2.1‖ < c+1 :=
      ((show Continuous (fun x : (ℝ × ℝ × ℂ × ℂ) × ℂ => ‖x.1.2.1‖) by
        fun_prop).tendsto ctr).eventually (gt_mem_nhds (by
          simp [ctr,Real.norm_eq_abs,abs_of_pos hc]))
    exact hs₁.and ((hdcont.continuousAt.eventually_ne hn).and
      (hu.tendsto.eventually (by rw [hd']; exact hp)))
  rw [nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [recurrence h c y hU, hb (c+1) (by positivity) δ hδ,
    eventually_gt_atTop 0] with X hX hx hpos
  obtain ⟨b,hsb⟩ := hX
  let v := y + (c*X-b)
  have hv : c+X⁻¹*(y-b) = v/X := by
    unfold v
    field_simp
    ring
  have hw : ‖v/X‖ < c+1 := by
    have h0 := hUV (Set.mk_mem_prod hsb (mem_of_mem_nhds hV))
    rw [← hv]
    exact h0.1
  have hvb : ‖axis v‖ ≤ (c+1)*X := by
    rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hpos] at hw
    simpa [axis] using ((div_lt_iff₀ hpos).mp hw).le
  let e := tilt (τ X) X (axis v) - D h (axis v)/2
  have he : e ∈ V := hsmall (by
    rw [mem_ball,dist_zero_right]
    exact hx (axis v) (by simp [axis]) hvb)
  have ht := (hUV (Set.mk_mem_prod hsb he)).2
  have ht' : axis (v/X) = axis v / X := by simp [axis,mul_div_assoc]
  refine ⟨v,?_⟩
  simpa only [den,combined_phase,hv,ht',show y+(c*X-b) = v from rfl,
    show Barrier.Over.axis v = axis v from rfl,e,add_sub_cancel] using ht

end Passage

/-- The distant competing root separates from the near roots on a compact half disk. -/
theorem passTest {h ε M : ℝ} {τ : ℝ → Measure ℝ} (hh : 0 < h)
    (he : 0 < ε) (hm : 0 < M) (hb : Balanced h τ) :
    ∀ᶠ X : ℝ in atTop, Test (τ X) ε M := by
  obtain ⟨r,y,c,hr,hr',hrε,hc,hd,hξ,hs⟩ := Passage.select hh he
  let ξ := (1+axis c) / (D h (axis y)/2)
  obtain ⟨δ,hδ,hsep⟩ := Passage.separate hs
  have ha : ∀ᶠ z in 𝓝 ξ, ‖z-1‖ < r ∧ ‖z-ξ‖ < δ := by
    have hz : Continuous (fun z : ℂ => ‖z-1‖) := by fun_prop
    filter_upwards [(hz.tendsto ξ).eventually (gt_mem_nhds hξ),
      ball_mem_nhds ξ hδ] with z hz' hz''
    exact ⟨hz',by rwa [← dist_eq_norm]⟩
  have ht : ∀ᶠ X : ℝ in atTop, ‖(X:ℂ)⁻¹‖ < δ := by
    filter_upwards [tendsto_inv_atTop_zero.norm.eventually
      (gt_mem_nhds (by simpa using hδ : ‖(0:ℝ)‖ < δ))] with X hX
    rwa [← Complex.ofReal_inv,Complex.norm_real]
  filter_upwards [Passage.approach hb hc hd ha,ht,hb 1 one_pos δ hδ,
    eventually_gt_atTop (2*M+2*r)] with X hx ht' hb' hX
  have hM : 2*M < X := (lt_add_of_pos_right _ (mul_pos two_pos hr)).trans hX
  have hrX : 2*r < X := (lt_add_of_pos_left _ (mul_pos two_pos hm)).trans hX
  obtain ⟨v,hv,hvr,hvδ⟩ := hx
  refine ⟨X,v,r,hM,hr,hr',hrε,hv,hvr,?_⟩
  intro w hw hw'
  have hwδ := hb' w hw (by rw [one_mul]; exact hw'.trans hrX.le)
  have hn := hsep ht' hvδ hwδ hw hw'
  rwa [← div_eq_mul_inv,add_sub_cancel] at hn

end
end MayerRatios.Sector
