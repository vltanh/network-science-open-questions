module

public import MayerRatios.FrontCoverPatch
public import MayerRatios.ShoreTranslate

@[expose] public section

namespace MayerRatios.Front.Cover

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d n : ℕ} {f : Space d → ℝ} {A : Set (Space d)} {L h t : ℝ}

def loss (A : Set (Space d)) (L h : ℝ) :=
  1 - volume.real (centres A L h) / volume.real A

def mean (A : Set (Space d)) (L : ℝ) :=
  crossing (Spread.cubeKernel d L) A Aᶜ / volume.real A

lemma loss_nonneg (hv : 0 < volume.real A) (L h : ℝ) : 0 ≤ loss A L h :=
  sub_nonneg.mpr ((div_le_one hv).mpr
    (measureReal_mono (centres_sub A L h) (Shore.Translation.finite hv)))

lemma mean_nonneg (A : Set (Space d)) (L : ℝ) : 0 ≤ mean A L := by
  unfold mean crossing
  simp_rw [missing_eq]
  exact div_nonneg (integral_nonneg fun _ => measureReal_nonneg) measureReal_nonneg

private lemma missing_int (hv : 0 < volume.real A) (L : ℝ) : IntegrableOn (missing A L) A := by
  refine IntegrableOn.of_bound (Shore.Translation.finite hv).lt_top
    (missing_meas A L).aestronglyMeasurable (volume.real (closedBall (0:Space d) L))
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ missing A L x from measureReal_nonneg)]
  exact missing_bound A L x

private lemma loss_eq (ha : MeasurableSet A) (hv : 0 < volume.real A) (L h : ℝ) :
    loss A L h = volume.real (A \ centres A L h) / volume.real A := by
  rw [loss,measureReal_sdiff (centres_sub _ _ _) (centresMeas ha L h)
    (Shore.Translation.finite hv),sub_div,div_self hv.ne']

lemma lower (ha : MeasurableSet A) (hv : 0 < volume.real A) (L h : ℝ) :
    h * loss A L h ≤ mean A L := by
  have hi := missing_int hv L
  have hC := centresMeas ha L h
  have hb : volume (A \ centres A L h) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset (Shore.Translation.finite hv)
  have he : (∫ _ in A \ centres A L h, h) ≤ ∫ x in A, missing A L x := by
    refine (setIntegral_mono_on (integrableOn_const hb) (hi.mono_set Set.sdiff_subset)
      (ha.diff hC) (fun x hx => le_of_not_gt fun hlt => hx.2 ⟨hx.1,hlt⟩)).trans ?_
    exact setIntegral_mono_set hi (.of_forall fun _ => measureReal_nonneg)
      (.of_forall Set.sdiff_subset)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at he
  rw [loss_eq ha hv,← mul_div_assoc,mean,crossing]
  simp_rw [missing_eq]
  exact div_le_div_of_nonneg_right he hv.le

lemma upper (ha : MeasurableSet A) (hv : 0 < volume.real A) (L : ℝ) (hh : 0 < h) :
    mean A L ≤ volume.real (closedBall (0:Space d) L) * loss A L h + h := by
  let C := volume.real (closedBall (0:Space d) L)
  have hi := missing_int hv L
  have hC := centresMeas ha L h
  have hs := centres_sub A L h
  have hV := Shore.Translation.finite hv
  have hb : volume (A \ centres A L h) ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hV
  have he : (∫ x in A \ centres A L h, missing A L x) ≤ ∫ _ in A \ centres A L h, C :=
    setIntegral_mono (hi.mono_set Set.sdiff_subset) (integrableOn_const hb) (missing_bound A L)
  have hg : (∫ x in centres A L h, missing A L x) ≤ ∫ _ in A, h := by
    refine (setIntegral_mono_on (hi.mono_set hs)
      (integrableOn_const (measure_ne_top_of_subset hs hV)) hC
      (fun _ hx => le_of_lt hx.2)).trans ?_
    exact setIntegral_mono_set (integrableOn_const hV) (.of_forall fun _ => hh.le)
      (.of_forall hs)
  rw [setIntegral_sdiff hC hi hs,setIntegral_const,smul_eq_mul,mul_comm] at he
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hg
  rw [mean,crossing,loss_eq ha hv,← mul_div_assoc]
  simp_rw [missing_eq]
  calc
    _ ≤ (C * volume.real (A \ centres A L h) + h * volume.real A) / volume.real A :=
      div_le_div_of_nonneg_right ((sub_le_iff_le_add.mp he).trans (add_le_add_right hg _)) hv.le
    _ = _ := by rw [add_div,mul_div_cancel_right₀ _ hv.ne']

lemma to_mean {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n))
    (hv : ∀ n, 0 < volume.real (A n)) {L : ℝ}
    (hp : ∀ h : ℝ, 0 < h → Tendsto (fun n => loss (A n) L h) atTop (𝓝 0)) :
    Tendsto (fun n => mean (A n) L) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun n => hb.trans_le (mean_nonneg (A n) L),?_⟩
  intro ε hε
  have hh := half_pos hε
  have ht := (hp _ hh).const_mul (volume.real (closedBall (0:Space d) L))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hh)] with n hn
  exact (upper (ha n) (hv n) L hh).trans_lt ((add_lt_add_left hn _).trans_eq (add_halves ε))

lemma from_mean {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n))
    (hv : ∀ n, 0 < volume.real (A n)) (hh : 0 < h)
    (he : Tendsto (fun n => mean (A n) L) atTop (𝓝 0)) :
    Tendsto (fun n => loss (A n) L h) atTop (𝓝 0) := by
  have ht := he.div_const h
  rw [zero_div] at ht
  refine squeeze_zero (fun n => loss_nonneg (hv n) L h) (fun n => ?_) ht
  rw [le_div_iff₀ hh,mul_comm]
  exact lower (ha n) (hv n) L h

end
end MayerRatios.Front.Cover

namespace MayerRatios

open Filter Topology MeasureTheory Front.Cover

/-- Full volume fraction at every scale is the Følner condition. -/
theorem edgeFull {d : ℕ} (hd : 0 < d) {A : ℕ → Set (Space d)}
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    (∀ L h : ℝ, 0 < L → 0 < h →
      Tendsto (fun n => volume.real (centres (A n) L h) / volume.real (A n)) atTop (𝓝 1)) ↔
      folner A := by
  constructor
  · intro hp
    have hL : 0 < (d:ℝ) := by exact_mod_cast hd
    apply (Shore.crossingCriterion (Front.Spread.cube_repulsive d hL) ha hv).mp
    refine to_mean ha hv (L := d) (fun h hh => ?_)
    simpa only [loss,sub_self] using (hp _ h hL hh).const_sub 1
  intro hf L h hL hh
  have he := (Shore.crossingCriterion (Front.Spread.cube_repulsive d hL) ha hv).mpr hf
  have hp := from_mean (L := L) ha hv hh he
  simpa only [loss,sub_sub_cancel,sub_zero] using hp.const_sub 1

end MayerRatios
