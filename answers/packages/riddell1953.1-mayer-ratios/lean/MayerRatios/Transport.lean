module

public import MayerRatios.TransportBase

/-! Independent displacement densities and normalization of the fixed-tree integral. -/

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}


private theorem densityProduct (ι : Type) [Fintype ι] {X : Type}
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {g : X → ℝ}
    (hg : Integrable g μ) (h₀ : ∀ x, 0 ≤ g x) :
    (Measure.pi fun _ : ι => μ.withDensity (fun x => ENNReal.ofReal (g x))) =
      (Measure.pi fun _ : ι => μ).withDensity fun y => ENNReal.ofReal (∏ i, g (y i)) := by
  have := isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  apply Measure.pi_eq
  intro s hs
  have hi (i : ι) : Integrable g (μ.restrict (s i)) := hg.restrict
  have hp := Integrable.fintype_prod (f := fun _ => g) hi
  have h₁ (y : ι → X) : 0 ≤ ∏ i, g (y i) := prod_nonneg fun i _ => h₀ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall h₁),
    integral_fintype_prod_eq_prod (fun _ => g),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg h₀)]
  refine prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall h₀)

theorem weightedIntegral [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f)
    (w : (ι → Tree.Draw d) → ℝ) :
    (∫ z : (ι → Space d) × (ι → ℝ), (∏ i, f (z.1 i)) * w (fun i => (z.1 i, z.2 i))
      ∂volume.prod (priorities ι)) = mass f ^ Fintype.card ι * (∫ z, w z ∂Tree.sample ι f) := by
  let g := fun x => f x / mass f
  have hm : 0 < mass f := hf.pos
  have hg : Integrable g volume := hf.integrable.div_const _
  have h₀ (x : Space d) : 0 ≤ g x := div_nonneg (hf.nonneg _) hm.le
  let μ := volume.withDensity fun x => ENNReal.ofReal (g x)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  have := prioritiesProbability ι
  have hpres := measurePreserving_arrowProdEquivProdArrow (Space d) ℝ ι
    (fun _ => μ) (fun _ => volume.restrict (Set.Icc 0 1))
  have eq : (∫ z, w z ∂Tree.sample ι f) =
      ∫ z : (ι → Space d) × (ι → ℝ), w (fun i => (z.1 i, z.2 i))
        ∂(Measure.pi (fun _ => μ)).prod (priorities ι) :=
    (hpres.symm.integral_comp' (w)).symm
  have hprod : Measurable (fun x : ι → Space d => ENNReal.ofReal (∏ i, g (x i))) :=
    (Finset.measurable_prod _ fun i _ =>
      (hf.meas.comp (measurable_pi_apply i)).div_const (mass f)).ennreal_ofReal
  have hfst : Measurable (fun z : (ι → Space d) × (ι → ℝ) =>
      ENNReal.ofReal (∏ i, g (z.1 i))) := hprod.comp measurable_fst
  rw [eq]
  unfold μ
  rw [densityProduct ι hg h₀, prod_withDensity_left hprod,
    integral_withDensity_eq_integral_toReal_smul hfst
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hp : 0 ≤ ∏ i, g (z.1 i) := prod_nonneg fun i _ => h₀ _
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]
  simp only [g, Finset.prod_div_distrib, Finset.prod_const, card_univ]
  field_simp

/-- Transport any bounded measurable tree test along the triangular displacement map. -/
theorem transportTest [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) (t : Tree ι)
    (w : (ι → Tree.Draw d) → ℝ) (hw : Measurable w) (hr : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    let F := fun z : (ι → Space d) × (ι → ℝ) =>
      (∏ i, f (t.increments z.1 i)) * w (fun i => (t.increments z.1 i, z.2 i))
    Integrable F (volume.prod (priorities ι)) ∧
    (∫ z, F z ∂volume.prod (priorities ι)) =
      mass f ^ Fintype.card ι * ∫ z, w z ∂Tree.sample ι f := by
  intro F₀
  have := prioritiesProbability ι
  have hpres := (incrementsPreserve t d).prod (MeasurePreserving.id (priorities ι))
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Space d) ℝ ι
  let F := fun z : (ι → Space d) × (ι → ℝ) => (∏ i, f (z.1 i)) * w (e.symm z)
  have hwt : Measurable (fun z => w (e.symm z)) :=
    hw.comp e.symm.measurable
  have hF : Integrable F (volume.prod (priorities ι)) := by
    have hi : Integrable (fun x : ι → Space d => ∏ i, f (x i)) volume :=
      Integrable.fintype_prod (μ := fun _ : ι => volume) (f := fun _ => f)
        (fun _ => hf.integrable)
    refine (hi.comp_fst (priorities ι)).mul_bdd (c := 1) hwt.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hr _).1]
    exact (hr _).2
  refine ⟨hpres.integrable_comp_of_integrable hF, ?_⟩
  have hmeas : Measurable F := (Finset.measurable_prod _ fun i _ =>
    hf.meas.comp ((measurable_pi_apply i).comp measurable_fst)).mul hwt
  have he := integral_map_of_stronglyMeasurable (μ := volume.prod (priorities ι))
    hpres.measurable hmeas.stronglyMeasurable
  rw [hpres.map_eq] at he
  exact he.symm.trans (weightedIntegral hf w)

/-- Normalization of the weighted displacement measure and priority average. -/
theorem positionedIntegral [Fintype ι] {f : Space d → ℝ} (hf : Repulsive f) (t : Tree ι) :
    Integrable (t.positioned f) (volume.prod (priorities ι)) ∧
    (∫ z, t.positioned f z ∂volume.prod (priorities ι)) =
      mass f ^ Fintype.card ι * t.integralWeight f := by
  exact transportTest hf t (t.weight f) (t.weight_meas hf) (t.weight_range hf)

end
end MayerRatios
