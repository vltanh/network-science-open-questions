module

public import MayerRatios.Vary

@[expose] public section

namespace MayerRatios.Variation

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

namespace CycleLower

open Test Away Away.Weighted

variable {d : ℕ} {F h : Space d → ℝ}

private abbrev Sites (d : ℕ) := (Fin 2 → Space d) × Space d

private def full (F h : Space d → ℝ) (z : Sites d) :=
  kernel F (fun _ => 1) z.1 * h z.2

private def miss (F h : Space d → ℝ) (z : Sites d) :=
  pinnedKernel F z.2 z.1 * h z.2

/-- The marked pair and the two tree steps close through the final site. -/
private def ringWeight (h : Space d → ℝ) (z : Sites d) :=
  h (z.1 0) * h (z.1 1 - z.1 0) * (h z.2 * h (z.1 1 + z.2))

private lemma full_int (hF : Repulsive F) (hh : Repulsive h) :
    Integrable (full F h) (volume.prod volume) :=
  (kernel_integral (Fin 2) hF unit_gate).1.mul_prod hh.integrable

private lemma miss_int (hF : Repulsive F) (hh : Repulsive h) :
    Integrable (miss F h) (volume.prod volume) := by
  have hm : Measurable (miss F h) := by
    refine (((kernel_meas hF unit_gate).comp measurable_fst).mul
      (Finset.measurable_prod _ fun i _ => ?_)).mul (hh.meas.comp measurable_snd)
    exact measurable_const.sub (hF.meas.comp
      (((measurable_pi_apply i).comp measurable_fst).add measurable_snd))
  refine (full_int hF hh).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · exact mul_nonneg (kernel_range hF z.2 z.1).1 (hh.nonneg _)
  exact mul_le_mul_of_nonneg_right (kernel_range hF z.2 z.1).2 (hh.nonneg _)

private lemma ring_int (hh : Repulsive h) :
    Integrable (ringWeight h) (volume.prod volume) := by
  have hx (i : Fin 2) : Measurable (fun z : Sites d => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hm : Measurable (ringWeight h) :=
    ((hh.meas.comp (hx 0)).mul (hh.meas.comp ((hx 1).sub (hx 0)))).mul
      ((hh.meas.comp measurable_snd).mul (hh.meas.comp ((hx 1).add measurable_snd)))
  refine (full_int hh hh).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · exact mul_nonneg (mul_nonneg (hh.nonneg _) (hh.nonneg _))
      (mul_nonneg (hh.nonneg _) (hh.nonneg _))
  exact mul_le_mul (Cycle.path hh z.1)
    (mul_le_of_le_one_right (hh.nonneg _) (hh.le_one _))
    (mul_nonneg (hh.nonneg _) (hh.nonneg _)) (positive hh unit_gate _)

/-- At fixed endpoint the two paths have identical integral by reflection. -/
private lemma square (hh : Repulsive h) :
    (∫ z, ringWeight h z ∂volume.prod volume) = energy h := by
  have hi := ring_int hh
  let e := (MeasurableEquiv.finTwoArrow (α := Space d)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_finTwoArrow (volume : Measure (Space d))).symm
  let g := fun x : Fin 2 → Space d => ∫ b, ringWeight h (x,b)
  rw [integral_prod _ hi]
  change (∫ x, g x) = _
  rw [← he.integral_comp' g]
  refine (integral_prod_symm _ (he.integrable_comp_of_integrable hi.integral_prod_left)).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∫ a, ∫ b, h a * h (x-a) * (h b * h (x+b))) = (∫ a, h a * h (a+x))^2
  have hs : (∫ a, h a * h (x-a)) = ∫ a, h a * h (a+x) := by
    rw [← integral_neg_eq_self (fun a : Space d => h a * h (x-a)) volume]
    simp only [hh.even,sub_neg_eq_add,add_comm x]
  simp_rw [integral_const_mul,integral_mul_const,add_comm x,hs,sq]

private lemma impact_difference (hF : Repulsive F) (hh : Repulsive h) :
    (∫ z, full F h z - miss F h z ∂volume.prod volume) =
      2 * (mass h * raw F 2 - impact F h 2) := by
  have hp : (∫ z, full F h z ∂volume.prod volume) = 2 * (mass h * raw F 2) := by
    unfold full
    rw [integral_prod_mul,norm_kernel _ hF unit_gate,Fintype.card_fin,gated_one,raw]
    unfold mass
    norm_num
    ring
  have hm : (∫ z, miss F h z ∂volume.prod volume) = 2 * impact F h 2 := by
    rw [integral_prod_symm _ (miss_int hF hh),impact,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [miss,integral_mul_const,norm_avoid _ hF,Fintype.card_fin]
    norm_num
    ring
  rw [integral_sub (full_int hF hh) (miss_int hF hh),hp,hm,mul_sub]

private lemma closes (hF : Repulsive F) (x : Fin 2 → Space d) (b : Space d) :
    F (x 1+b) ≤ 1 - background F b x := by
  rw [background,Fin.prod_univ_two]
  linarith only [mul_nonneg (hF.nonneg (x 0+b)) (sub_nonneg.mpr (hF.le_one (x 1+b)))]

private lemma retain_path (hF : Repulsive F) (hh : Repulsive h)
    {t : ℝ} (ht : 0 ≤ t) (htF : ∀ x, t * h x ≤ F x) (z : Sites d) :
    t^3 * ringWeight h z ≤ full F h z - miss F h z := by
  rcases z with ⟨x,b⟩
  have hp : t*h (x 0) * (t*h (x 1-x 0)) ≤ kernel F (fun _ => 1) x :=
    (mul_le_mul (htF _) (htF _) (mul_nonneg ht (hh.nonneg _)) (hF.nonneg _)).trans
      (Cycle.path hF x)
  have he := (htF _).trans (closes hF x b)
  calc
    _ = t*h (x 0) * (t*h (x 1-x 0)) * (t*h (x 1+b)) * h b := by
      simp only [ringWeight]
      ring
    _ ≤ kernel F (fun _ => 1) x * (1 - background F b x) * h b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hp he (mul_nonneg ht (hh.nonneg _)) (positive hF unit_gate _)) (hh.nonneg _)
    _ = _ := by simp only [full,miss,pinnedKernel]; ring

end CycleLower

open CycleLower

theorem lossLower {d : ℕ} {F h : Space d → ℝ} (hF : Repulsive F) (hh : Repulsive h)
    {t : ℝ} (ht : 0 ≤ t) (htF : ∀ x, t * h x ≤ F x) :
    t^3 * energy h ≤ 2 * (mass h * raw F 2 - impact F h 2) := by
  rw [← square hh,← integral_const_mul,← impact_difference hF hh]
  exact integral_mono ((ring_int hh).const_mul _) ((full_int hF hh).sub (miss_int hF hh))
    (retain_path hF hh ht htF)

end
end MayerRatios.Variation
