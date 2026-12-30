module

public import MayerRatios.SoftArc

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

open Complex Metric
variable {L R : ℝ} {A : ℂ → ℂ}

lemma open_strip (R : ℝ) : IsOpen (strip R) :=
  (isOpen_lt continuous_const continuous_im).union (isOpen_Ioo.preimage continuous_re)

lemma crossing_data (hL : 2 < L)
    (hs : ∀ w ∈ arc, (tilt L w).im < 0 ∨ 0 < (tilt L w).re)
    (ht : (tilt L (vertical (-2) Real.pi)).im < 0)
    (hb : 0 < (tilt L (vertical (-2) (5*Real.pi/6))).im) :
    ∃ R : ℝ, 1 ≤ R ∧ start L ∈ Set.Ioo 0 R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ f, Law f → distance (opening L) f < δ → ∃ A, RealInverse f A R ∧
        AnalyticOnNhd ℂ A (track L) ∧ Set.MapsTo A (track L) (strip R) ∧
        0 < (A (upperEnd L)).im ∧ (A (lowerEnd L)).im < 0 := by
  obtain ⟨hn,hu,hd⟩ := endpoints hL hs ht hb
  have ha : AnalyticOnNhd ℂ (change (opening L)) (track L) :=
    fun z hz => analyticAt_id.div (analytic_factor _ _) (hn z hz).1
  obtain ⟨C,hC⟩ := (compact L).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨R,hR⟩ := exists_gt (max 1 (max C (start L)))
  obtain ⟨hh,hR⟩ := max_lt_iff.mp hR
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  have him : change (opening L) '' track L ⊆ strip R := by
    rintro _ ⟨s,hs',rfl⟩
    exact (hn s hs').2.imp_right fun hz =>
      ⟨hz,(re_le_norm _).trans_lt ((hC _ hs').trans_lt h₁)⟩
  obtain ⟨e,he,he'⟩ := ((compact L).image_of_continuousOn ha.continuousOn).exists_thickening_subset_open
    (open_strip R) him
  let ε := min e (min (change (opening L) (upperEnd L)).im (-(change (opening L) (lowerEnd L)).im))
  have hp : 0 < ε := lt_min he (lt_min hu (neg_pos.mpr hd))
  obtain ⟨δ,hδ,hx⟩ := inverse_on_compact (opening_range hL) hh.le hp (compact L)
    (fun _ hz => (hn _ hz).1)
  refine ⟨R,hh.le,⟨by unfold start; linarith,h₂⟩,δ,hδ,?_⟩
  intro f hf h
  obtain ⟨A,hr,ha',hw⟩ := hx f hf h
  have hi (s : ℂ) (hv : s ∈ track L) :
      |(A s).im - (change (opening L) s).im| < ε := by
    rw [← sub_im]
    exact (abs_im_le_norm _).trans_lt (hw s hv).1
  refine ⟨A,hr,ha',?_,?_,?_⟩
  · intro s hv
    exact he' (mem_thickening_iff.mpr ⟨_,⟨s,hv,rfl⟩,
      by rw [dist_eq_norm]; exact (hw s hv).1.trans_le (min_le_left _ _)⟩)
  · have h₃ := abs_lt.mp ((hi _ (upper_mem L)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [h₃.1]
  have h₃ := abs_lt.mp ((hi _ (lower_mem L)).trans_le
    ((min_le_right _ _).trans (min_le_right _ _)))
  linarith [h₃.2]

lemma meets_real (ha : AnalyticOnNhd ℂ A (track L))
    (hu : 0 < (A (upperEnd L)).im) (hd : (A (lowerEnd L)).im < 0) :
    ∃ s ∈ track L, 0 < s.im ∧ (A s).im = 0 := by
  have hc : Continuous (fun y => point L (vertical (-2) y)) := by
    unfold point vertical
    fun_prop
  have hi : ContinuousOn (fun y => (A (point L (vertical (-2) y))).im)
      (Set.Icc (5*Real.pi/6) Real.pi) :=
    continuous_im.comp_continuousOn (ha.continuousOn.comp hc.continuousOn (descend_mem L))
  obtain ⟨y,hy,h⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
    5*Real.pi/6 ≤ Real.pi) hi (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hd.le,hu.le⟩)
  refine ⟨_,descend_mem L _ hy,?_,h⟩
  simp [point,vertical,div_eq_mul_inv]
  linarith [hy.1,Real.pi_pos]

end
end MayerRatios.Soft
