module

public import MayerRatios.SoftVolumeOrder

@[expose] public section

namespace MayerRatios.Soft.Ordered

open Filter Finset MeasureTheory Test Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {L : ℝ} {ι κ : Type}
variable [Fintype ι]

lemma base_relabel [Fintype κ] (hf : Law f) (e : ι ≃ κ) {x : ι → Space 1}
    {y : κ → Space 1} (he : ∀ i, y (e i) = x i) : base f p L y = base f p L x := by
  rw [base, base, Canon.gas_equiv e x y he hf.toRepulsive]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun i => by rw [he]).symm

lemma least_relabel [Fintype κ] (hf : Law f) (e : ι ≃ κ) {x : ι → Space 1}
    {y : κ → Space 1} (he : ∀ i, y (e i) = x i) (i : ι) :
    least f p L (e i) y = least f p L i x := by
  refine if_congr ?_ (base_relabel hf e he) rfl
  simp only [Gap.first, ← e.forall_congr_right, he]

lemma base_integrable (hf : Law f) (hp : Boundary p) (L : ℝ) :
    Integrable (base (ι := ι) f p L) volume := by
  have hm : Measurable (fun x : ι → Space 1 => ∏ i, p (x i 0)) :=
    Finset.measurable_prod _ fun i _ =>
      hp.meas.comp ((measurable_pi_apply _).comp (measurable_pi_apply i))
  apply (Canon.gas_int ι hf.toRepulsive measurableSet_Icc (finite_box L)).mul_bdd (c := 1)
    hm.aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (prod_nonneg (fun i _ => (hp.bounds (x i 0)).1))]
  exact prod_le_one₀ (fun _ _ => (hp.bounds _).1) fun _ _ => (hp.bounds _).2

lemma least_integrable (hf : Law f) (hp : Boundary p) (L : ℝ) (i : ι) :
    Integrable (least f p L i) volume := by
  have hv (j : ι) : Measurable (fun x : ι → Space 1 => x j 0) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hs : MeasurableSet {x : ι → Space 1 | Gap.first i x} := by
    simp only [Gap.first, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hv i) (hv j)
  exact (base_integrable hf hp L).indicator hs

/-- Almost every configuration has a unique leftmost label, even when coincidences
can have positive Boltzmann weight. -/
lemma least_sum [Nonempty ι] (f : Space 1 → ℝ) (p : ℝ → ℝ) (L : ℝ) :
    ∀ᵐ x : ι → Space 1, base f p L x = ∑ i, least f p L i x := by
  filter_upwards [ShiftRoot.coordinate_distinct ι (0 : Fin 1)] with x hx
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => x i 0) univ_nonempty
  have hmin : Gap.first i x := fun j => hi j (mem_univ _)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact (ite_eq_left hmin).symm
  intro j _ hne
  apply ite_eq_right
  intro hm
  exact hne (Option.some.inj (hx (a₁ := some j) (a₂ := some i)
    (le_antisymm (hm i) (hmin j))))

lemma least_integral (hf : Law f) (hp : Boundary p) (L : ℝ) (i : ι) :
    (∫ x : ι → Space 1, base f p L x) = Fintype.card ι * ∫ x, least f p L i x := by
  let : Nonempty ι := ⟨i⟩
  have he (j : ι) : (∫ x, least f p L j x) = ∫ x, least f p L i x := by
    apply Canon.relabel (Equiv.swap j i)
    intro x y h
    simpa only [Equiv.swap_apply_left] using
      (least_relabel (p := p) (L := L) hf (Equiv.swap j i) h j)
  rw [integral_congr_ae (least_sum f p L),
    integral_finsetSum _ (fun j _ => least_integrable hf hp L j),
    sum_congr rfl (fun j _ => he j), sum_const, nsmul_eq_mul, card_univ]

end
end MayerRatios.Soft.Ordered
