module

public import MayerRatios.EnclosureExactInterval

@[expose] public section

namespace MayerRatios.Counts.Deletion

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {y b B : ℝ} {Q : ℕ → ℕ → ℝ} {a t : ℕ → ℝ} {N : ℕ → ℕ}

lemma cost_continuous (hy : 0 < y) : ContinuousAt cost y := by
  unfold cost
  fun_prop (disch := positivity)

lemma choose_interval (hy : 0 < y) (hb : cost y < b) :
    ∃ h : ℝ, 0 < h ∧ 0 < y-2*h ∧ cost (y-3*h/2) < b-7*h := by
  have hg : Tendsto (fun h : ℝ => y-3*h/2) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ => y-3*h/2) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hb' : Tendsto (fun h : ℝ => b-7*h) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun h : ℝ => b-7*h) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hc := ((cost_continuous hy).tendsto.comp hg).eventually_lt hb' hb
  have ht : ∀ᶠ h : ℝ in 𝓝[>] 0, h < y/2 :=
    (eventually_lt_nhds (by positivity : 0 < y/2)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,h₁,h₂,h₃⟩ := (hp.and (ht.and hc)).exists
  exact ⟨h,h₁,by linarith only [h₂],h₃⟩

lemma cardinality {h : ℝ} (hh : 0 < h) :
    ∀ᶠ u : ℝ in atTop, u+1 ≤ Real.exp (h*u) := by
  have hs : Tendsto (fun u : ℝ => u+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hs.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < h/2))] with u hu hl
  have hp : 0 < u+1 := by linarith only [hu]
  rw [← Real.log_le_iff_le_exp hp]
  rw [id,Real.norm_of_nonneg hp.le] at hl
  exact ((le_abs_self _).trans hl).trans (by nlinarith only [hu,hh])

lemma upper (hw : ∀ᶠ j in atTop, Weights (Q j)) (ha : Tendsto a atTop atTop)
    (h : largeDeviations Q a t) (hy : 0 < y)
    (hn : Tendsto (fun j => shortfall (a j) (t j) (N j)) atTop (𝓝 y)) (hb : b < cost y) :
    ∀ᶠ j in atTop, prob (Q j) (t j) (N j) < Real.exp (-a j*b) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((cost_continuous hy).tendsto (lt_mem_nhds hc'))
  have hup := h.1 (Metric.closedBall y r) Metric.isClosed_closedBall c (fun _ hx _ => hr' hx)
  filter_upwards [hw,ha.eventually (eventually_gt_atTop 0),hup,
    hn.eventually (Metric.closedBall_mem_nhds y hr)] with j hwj haj huj hnj
  refine ((atom_le hwj hnj).trans huj).trans_lt (Real.exp_lt_exp.mpr ?_)
  exact mul_lt_mul_of_neg_left hc (neg_lt_zero.mpr haj)

lemma lower (hw : ∀ᶠ j in atTop, Weights (Q j)) (ha : Tendsto a atTop atTop)
    (ht : Tendsto t atTop atTop)
    (hd : ∀ᶠ j in atTop, ∀ n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ B*a j*Q j n)
    (h : largeDeviations Q a t) (hy : 0 < y)
    (hn : Tendsto (fun j => shortfall (a j) (t j) (N j)) atTop (𝓝 y)) (hb : cost y < b) :
    ∀ᶠ j in atTop, Real.exp (-a j*b) < prob (Q j) (t j) (N j) := by
  obtain ⟨u,hu,hu',hu''⟩ := choose_interval hy hb
  obtain ⟨c,hc,hc'⟩ := exists_between hu''
  have hlow := h.2 (Set.Ioo (y-2*u) (y-u)) isOpen_Ioo (y-3*u/2)
    ⟨by linarith only [hu],by linarith only [hu]⟩ (by linarith only [hu,hu']) c hc
  have hG := hn.eventually (Ioo_mem_nhds (sub_lt_self y hu) (lt_add_of_pos_right y hu))
  filter_upwards [hw,hd,hlow,hG,ha.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (2*(y+u))),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (2*B)),
    ha.eventually (cardinality hu)] with j hwj hdj hlj hnj haj htj hbj hsj
  have ht' : 0 < t j := by linarith only [htj,hy,hu]
  have hN := half haj ht' (hnj.2.trans (by linarith only [htj]))
  have he := event_le hwj hdj haj ht' hbj hu' hN hnj
  have hr := mul_le_mul_of_nonneg_right hsj
    (mul_nonneg (Real.exp_pos (6*u*a j)).le (hwj.prob_nonneg (t j) (N j)))
  have hl := (hlj.trans he).trans hr
  rw [← mul_assoc,← Real.exp_add] at hl
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos (u*a j+6*u*a j)).le
  refine lt_of_lt_of_le ?_ hl
  rw [← Real.exp_add,Real.exp_lt_exp]
  linarith only [mul_lt_mul_of_pos_left hc' haj]

end
end MayerRatios.Counts.Deletion
