module

public import MayerRatios.Shore

@[expose] public section

namespace MayerRatios.Shore.Clip

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}

lemma pressure_lower (hf : Repulsive f) (t : ℝ) :
    Real.exp (-(Real.exp t) * mass f) * Real.exp t ≤ physicalPressure f t := by
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos t
  unfold physicalPressure
  refine le_csInf ⟨_,1,by norm_num,rfl⟩ ?_
  rintro b ⟨N,hN,rfl⟩
  have hD : Region (cube d N) := ⟨measurableSet_Icc,Box.cubeFinite d N⟩
  have hg := hD.flat hz.le
  have he := Fields.log_lower hf emptyField hg hg.nonneg (flat_le _ hz.le)
  simp only [sub_zero,partZero hf,Real.log_one] at he
  change _ ≤ Real.log (Z f (cube d N) (Real.exp t)) at he
  rw [logZ] at he
  unfold flat mask at he
  rw [integral_const_mul,integral_indicator_one hD.meas,Box.cubeVolume,← mul_assoc] at he
  exact (le_div_iff₀ (by positivity : 0 < (N:ℝ)^d)).mpr he

private lemma joint (hf : Repulsive f) (hv : volume A ≠ ⊤) (D : Set (Space d)) :
    Integrable (Function.uncurry fun x y => f (x-y))
      ((volume.restrict A).prod (volume.restrict D)) := by
  have hm : Measurable (fun q : Space d × Space d => f (q.1-q.2)) :=
    hf.meas.comp (measurable_fst.sub measurable_snd)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun x => (hf.integrable.comp_sub_left x).integrableOn,?_⟩
  refine (Averaging.potential_int hf D hv).congr (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact (Real.norm_of_nonneg (hf.nonneg _)).symm

lemma exterior (hf : Repulsive f) (hv : volume A ≠ ⊤) (c : ℝ) :
    Measurable (fun y => c * ∫ x in A, f (x-y)) ∧
    Integrable (fun y => c * ∫ x in A, f (x-y)) ∧
    ∀ D : Set (Space d), c * crossing f A D = ∫ y in D, c * ∫ x in A, f (x-y) := by
  have hm : Measurable (fun q : Space d × Space d => f (q.2-q.1)) :=
    hf.meas.comp (measurable_snd.sub measurable_fst)
  have hi := (joint hf hv Set.univ).integral_prod_right.const_mul c
  rw [Measure.restrict_univ] at hi
  refine ⟨measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable,hi,?_⟩
  intro D
  rw [crossing,integral_integral_swap (f := fun x y => f (x-y)) (joint hf hv D),
    integral_const_mul]

/-- Enlarge the region at points where the interaction exceeds a fixed positive cost. -/
lemma choose_region (ha : MeasurableSet A) (hv : volume A ≠ ⊤) {P : ℝ} (hp : 0 < P)
    {g : Space d → ℝ} (hm : Measurable g) (hi : Integrable g) :
    ∃ B : Set (Space d), MeasurableSet B ∧ volume B ≠ ⊤ ∧ A ⊆ B ∧
      (∫ y in Aᶜ, min P (g y)) =
        (volume.real B - volume.real A) * P + ∫ y in Bᶜ, g y := by
  let B := A ∪ {y | P < g y}
  have hb : MeasurableSet B := ha.union (measurableSet_lt measurable_const hm)
  have hV : volume B ≠ ⊤ := measure_union_ne_top hv (hi.measure_gt_lt_top hp).ne
  have hs : A ⊆ B := Set.subset_union_left
  refine ⟨B,hb,hV,hs,?_⟩
  have he : Aᶜ = (B \ A) ∪ Bᶜ := by
    ext y
    by_cases h : y ∈ B
    · simp [h]
    simp [h,show y ∉ A from fun hy => h (hs hy)]
  have hd : Disjoint (B \ A) Bᶜ := Set.disjoint_left.mpr fun _ h h' => h' h.1
  have h₁ : Set.EqOn (fun y => min P (g y)) (fun _ => P) (B \ A) := by
    intro y hy
    exact min_eq_left ((hy.1.resolve_left hy.2).le)
  have h₂ : Set.EqOn (fun y => min P (g y)) g Bᶜ := by
    intro y hy
    exact min_eq_right (le_of_not_gt fun h => hy (Or.inr h))
  have hc : IntegrableOn (fun _ => P) (B \ A) :=
    integrableOn_const (measure_ne_top_of_subset Set.sdiff_subset hV)
  rw [he,setIntegral_union hd hb.compl (hc.congr_fun h₁.symm (hb.diff ha))
    (hi.integrableOn.congr_fun h₂.symm hb.compl),setIntegral_congr_fun (hb.diff ha) h₁,
    setIntegral_congr_fun hb.compl h₂,setIntegral_const,smul_eq_mul,measureReal_sdiff hs ha hV]

end
end MayerRatios.Shore.Clip

namespace MayerRatios.Shore

open MeasureTheory

/-- Pay for exterior volume only where that is cheaper than the interaction. -/
theorem clippedPressure {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) (t : ℝ)
    (hbound : ∀ B : Set (Space d), MeasurableSet B → volume B ≠ ⊤ → A ⊆ B →
      logPartition f A t ≤ volume.real B * physicalPressure f t + (Real.exp t)^2 * crossing f A Bᶜ) :
    logPartition f A t - volume.real A * physicalPressure f t ≤
      ∫ y in Aᶜ, min (physicalPressure f t) ((Real.exp t)^2 * ∫ x in A, f (x-y)) := by
  obtain ⟨hm,hi,he⟩ := Clip.exterior hf hv ((Real.exp t)^2)
  have hp := (mul_pos (Real.exp_pos _) (Real.exp_pos t)).trans_le (Clip.pressure_lower hf t)
  obtain ⟨B,hB,hV,hs,hu⟩ := Clip.choose_region ha hv hp hm hi
  rw [hu,← he Bᶜ,sub_mul]
  linarith only [hbound B hB hV hs]

end MayerRatios.Shore
