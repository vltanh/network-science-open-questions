module

public import MayerRatios.ShoreDefs
public import MayerRatios.Positive

@[expose] public section

namespace MayerRatios.Shore.Averaging

open Filter Topology MeasureTheory Physical
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A B D E : Set (Space d)}

lemma integrable_on {h : Space d → ℝ} {M : ℝ} (hm : Measurable h)
    (hb : ∀ x, 0 ≤ h x ∧ h x ≤ M) (hv : volume A ≠ ⊤) : IntegrableOn h A :=
  IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hv) hm.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)

lemma shift_meas (ha : MeasurableSet A) (a : Space d) : MeasurableSet (shift A a) :=
  ha.preimage (measurable_const.add measurable_id)

lemma shift_finite (hv : volume A ≠ ⊤) (a : Space d) : volume (shift A a) ≠ ⊤ := by
  rwa [shift,measure_preimage_add]

lemma shift_volume (A : Set (Space d)) (a : Space d) :
    volume.real (shift A a) = volume.real A := by
  rw [shift,Measure.real,measure_preimage_add,Measure.real]

lemma shift_integral (ha : MeasurableSet A) (a : Space d) (g : Space d → ℝ) :
    (∫ x in shift A a, g x) = ∫ x in A, g (a+x) := by
  rw [← integral_indicator (shift_meas ha a),← integral_indicator ha,
    ← integral_add_left_eq_self ((shift A a).indicator g) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [shift,Set.indicator,hx]

/-- Interaction of a point with a region, bounded by the mass of the gas. -/
def potential (f : Space d → ℝ) (D : Set (Space d)) (x : Space d) :=
  ∫ y in D, f (x-y)

lemma potential_meas (hf : Repulsive f) (D : Set (Space d)) : Measurable (potential f D) := by
  have hm : Measurable (fun q : Space d × Space d => f (q.1-q.2)) :=
    hf.meas.comp (measurable_fst.sub measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable

lemma potential_range (hf : Repulsive f) (D : Set (Space d)) (x : Space d) :
    0 ≤ potential f D x ∧ potential f D x ≤ mass f := by
  have hi := hf.integrable.comp_sub_left x
  refine ⟨integral_nonneg fun _ => hf.nonneg _,?_⟩
  exact (setIntegral_le_integral hi
    (Eventually.of_forall fun y => hf.nonneg (x-y))).trans_eq
      (integral_sub_left_eq_self f volume x)

lemma potential_int (hf : Repulsive f) (D : Set (Space d)) (hv : volume A ≠ ⊤) :
    IntegrableOn (potential f D) A :=
  integrable_on (potential_meas hf _) (potential_range hf _) hv

lemma crossing_mono (hf : Repulsive f) (ha : A ⊆ B) (he : E ⊆ D) (hv : volume B ≠ ⊤) :
    crossing f A E ≤ crossing f B D := by
  change (∫ x in A, potential f E x) ≤ ∫ x in B, potential f D x
  apply le_trans _ (setIntegral_mono_set (potential_int hf D hv)
    (Eventually.of_forall fun x => (potential_range hf D x).1) (Eventually.of_forall ha))
  refine integral_mono ((potential_int hf E hv).mono_set ha)
    ((potential_int hf D hv).mono_set ha) ?_
  intro x
  exact setIntegral_mono_set (hf.integrable.comp_sub_left x).integrableOn
    (Eventually.of_forall fun _ => hf.nonneg _) (Eventually.of_forall he)

lemma crossing_shift (f : Space d → ℝ) (ha : MeasurableSet A)
    (he : MeasurableSet E) (a : Space d) :
    crossing f (shift A a) (shift E a) = crossing f A E := by
  rw [crossing,shift_integral ha]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [shift_integral he]
  simp only [add_sub_add_left_eq_sub]

lemma crossing_total (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤) :
    crossing f A A + crossing f A Aᶜ = volume.real A * mass f := by
  change (∫ x in A, potential f A x) + (∫ x in A, potential f Aᶜ x) = _
  rw [← integral_add (potential_int hf A hv) (potential_int hf Aᶜ hv),
    ← smul_eq_mul,← setIntegral_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_add_compl ha (hf.integrable.comp_sub_left x)).trans
    (integral_sub_left_eq_self f volume x)

lemma crossing_split (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hs : A ⊆ D) :
    crossing f A (D \ A) = crossing f A D - crossing f A A := by
  change (∫ x in A, potential f (D \ A) x) = (∫ x in A, potential f D x) -
    (∫ x in A, potential f A x)
  rw [← integral_sub (potential_int hf D hv) (potential_int hf A hv)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact setIntegral_sdiff ha (hf.integrable.comp_sub_left x).integrableOn hs

lemma clip_loss (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hb : MeasurableSet B) (hs : B ⊆ A) (t : ℝ) :
    logPartition f A t ≤ logPartition f B t + (volume.real A - volume.real B) * Real.exp t := by
  have hbv := measure_ne_top_of_subset hs hv
  have he := ha.diff hb
  have hev := measure_ne_top_of_subset (Set.sdiff_subset (t := B)) hv
  have heq : B ∪ A \ B = A := by rw [Set.union_sdiff_self,Set.union_eq_self_of_subset_left hs]
  have hu := domainUnion hf hb he hbv hev t
  rw [heq] at hu
  have hl := Real.log_le_log (positive hf ha hv t) hu
  rw [Real.log_mul (positive hf hb hbv t).ne' (positive hf he hev t).ne'] at hl
  rw [← measureReal_sdiff hs hb hv]
  exact hl.trans (add_le_add le_rfl (log_bounds hf he hev t).2)

end
end MayerRatios.Shore.Averaging
