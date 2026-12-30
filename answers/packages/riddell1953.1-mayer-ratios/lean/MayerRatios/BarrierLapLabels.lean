module

public import MayerRatios.BarrierLapOrder

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter Finset MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {L : ℝ} {a : Bool} {ι κ : Type}
variable [Fintype ι]

lemma base_relabel [Fintype κ] (hf : Repulsive f) (e : ι ≃ κ) {x : ι → Space 1}
    {y : κ → Space 1} (he : ∀ i, y (e i) = x i) : base f a L y = base f a L x := by
  rw [base,base,Canon.gas_equiv e x y he hf]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun i => by rw [he]).symm

lemma least_relabel [Fintype κ] (hf : Repulsive f) (e : ι ≃ κ) {x : ι → Space 1}
    {y : κ → Space 1} (he : ∀ i, y (e i) = x i) (i : ι) :
    least f a L (e i) y = least f a L i x := by
  refine if_congr ?_ (base_relabel hf e he) rfl
  simp only [Gap.first,← e.forall_congr_right,he]

lemma base_integrable (hf : Repulsive f) (a : Bool) (L : ℝ) :
    Integrable (base (ι := ι) f a L) volume := by
  have hm : Measurable (fun x : ι → Space 1 => ∏ i, gate f a (x i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    cases a
    · exact measurable_const
    exact measurable_const.sub (hf.meas.comp (measurable_pi_apply _))
  apply (Canon.gas_int ι hf measurableSet_Icc (finite_box L)).mul_bdd (c := 1)
    hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  cases a
  · simp [gate]
  rw [gate,ite_eq_left rfl,abs_of_nonneg (sub_nonneg.mpr (hf.le_one _))]
  exact sub_le_self _ (hf.nonneg _)

lemma least_integrable (hf : Repulsive f) (a : Bool) (L : ℝ) (i : ι) :
    Integrable (least f a L i) volume := by
  have hv (j : ι) : Measurable (fun x : ι → Space 1 => x j 0) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hs : MeasurableSet {x : ι → Space 1 | Gap.first i x} := by
    simp only [Gap.first,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hv i) (hv j)
  exact (base_integrable hf a L).indicator hs

lemma tie (hf : Nearest f) (x : ι → Space 1) {i j : ι} (hij : i ≠ j)
    (he : x i 0 = x j 0) : base f a L x = 0 := by
  have h : x i = x j := by rw [← Gap.as_constant (x i),he,Gap.as_constant]
  have hs : s(i,j) ∈ (⊤ : SimpleGraph ι).edgeFinset := by simpa using hij
  have hz : boltzmann f x = 0 := by
    rw [Canon.boltzmann_product]
    refine prod_eq_zero hs ?_
    rw [Canon.pair_eq hf.toRepulsive,h,sub_self,hf.core,add_neg_cancel]
  rw [base,Canon.gas,hz,mul_zero,zero_mul]

lemma least_sum [Nonempty ι] (hf : Nearest f) (a : Bool) (L : ℝ) (x : ι → Space 1) :
    base f a L x = ∑ i, least f a L i x := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => x i 0) univ_nonempty
  have hmin : Gap.first i x := fun j => hi j (mem_univ _)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact (ite_eq_left hmin).symm
  intro j _ hne
  rw [least]
  split
  · rename_i hm
    exact tie hf x hne (le_antisymm (hm i) (hmin j))
  rfl

lemma least_integral (hf : Nearest f) (a : Bool) (L : ℝ) (i : ι) :
    (∫ x : ι → Space 1, base f a L x) = Fintype.card ι * ∫ x, least f a L i x := by
  let : Nonempty ι := ⟨i⟩
  have he (j : ι) : (∫ x, least f a L j x) = ∫ x, least f a L i x := by
    apply Canon.relabel (Equiv.swap j i)
    intro x y h
    simpa only [Equiv.swap_apply_left] using
      (least_relabel (a := a) (L := L) hf.toRepulsive (Equiv.swap j i) h j)
  simp_rw [least_sum hf a L]
  rw [integral_finsetSum _ (fun j _ => least_integrable hf.toRepulsive a L j),
    sum_congr rfl (fun j _ => he j),sum_const,nsmul_eq_mul,card_univ]

end
end MayerRatios.Barrier.Interval
