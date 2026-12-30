module

public import MayerRatios.GapIntegralOrder

@[expose] public section

namespace MayerRatios.Jacobi.Gap

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {b L : ℝ} {a : Bool} {ι κ : Type}

lemma base_relabel (e : ι ≃ κ) {x : ι → Space 1} {y : κ → Space 1}
    (he : ∀ i, y (e i) = x i) : base b a L y = base b a L x := by
  refine if_congr ?_ rfl rfl
  simp only [fits,← e.forall_congr_right,he,ne_eq,e.injective.eq_iff]

lemma least_relabel (e : ι ≃ κ) {x : ι → Space 1} {y : κ → Space 1}
    (he : ∀ i, y (e i) = x i) (i : ι) : least b a L (e i) y = least b a L i x := by
  refine if_congr ?_ (base_relabel e he) rfl
  simp only [first,← e.forall_congr_right,he]

variable [Fintype ι]

lemma free_value (hf : Repulsive (shell b)) (L : ℝ) (x : ι → Space 1) :
    base b false L x = Canon.gas (shell b) (sectionBox L) x := by
  by_cases hc : ∀ i, x i 0 ∈ Set.Icc (0:ℝ) L
  · rw [Canon.gas,Region.covers (fun i => (in_box (x i)).mpr (hc i)),one_mul,
      Canon.boltzmann_product]
    by_cases hp : ∀ i j, i ≠ j → shell b (x i - x j) = 0
    · rw [base,ite_eq_left (show fits b false L x from ⟨hc,hp,by simp⟩)]
      symm
      refine prod_eq_one fun e he => ?_
      induction e using Sym2.ind with
      | _ i j =>
        simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] at he
        rw [Canon.pair_eq hf,hp _ _ he,neg_zero,add_zero]
    rw [base,ite_eq_right (show ¬fits b false L x from fun h => hp h.2.1)]
    push Not at hp
    obtain ⟨i,j,hij,h⟩ := hp
    have h₁ : shell b (x i - x j) = 1 := by
      unfold shell at h ⊢
      split at h
      · exact ite_eq_left (by assumption)
      exact (h rfl).elim
    have he : s(i,j) ∈ (⊤ : SimpleGraph ι).edgeFinset := by simpa using hij
    symm
    refine prod_eq_zero he ?_
    rw [Canon.pair_eq hf,h₁]
    norm_num
  rw [base,ite_eq_right (show ¬fits b false L x from fun h => hc h.1)]
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have hm : x i ∉ sectionBox L := fun h => hi ((in_box _).mp h)
  have hz : inside (sectionBox L) x = 0 :=
    prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hm _)
  rw [Canon.gas,hz,zero_mul]

lemma base_integrable (hf : Repulsive (shell b)) (a : Bool) (L : ℝ) :
    Integrable (base (ι := ι) b a L) volume := by
  let S := {x : ι → Space 1 | a = true → ∀ i, shell b (x i) = 0}
  have hs : MeasurableSet S := by
    have hh : MeasurableSet {x : ι → Space 1 | ∀ i, shell b (x i) = 0} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      exact measurableSet_eq_fun (hf.meas.comp (measurable_pi_apply i)) measurable_const
    cases a
    · simp [S]
    simpa [S] using hh
  have he : base (ι := ι) b a L = S.indicator (Canon.gas (shell b) (sectionBox L)) := by
    funext x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h,← free_value hf]
      change a = true → ∀ i, shell b (x i) = 0 at h
      refine if_congr ?_ rfl rfl
      exact ⟨fun q => ⟨q.1,q.2.1,by simp⟩,fun q => ⟨q.1,q.2.1,h⟩⟩
    rw [Set.indicator_of_notMem h,base]
    exact ite_eq_right fun h' => h h'.2.2
  rw [he]
  exact (Canon.gas_int ι hf measurableSet_Icc (finite_box L)).indicator hs

lemma least_integrable (hf : Repulsive (shell b)) (a : Bool) (L : ℝ) (i : ι) :
    Integrable (least b a L i) volume := by
  have hv (j : ι) : Measurable (fun x : ι → Space 1 => x j 0) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hs : MeasurableSet {x : ι → Space 1 | first i x} := by
    simp only [first,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hv i) (hv j)
  exact (base_integrable hf a L).indicator hs

/-- Ties have zero weight because zero lies in the hard core. -/
lemma least_sum [Nonempty ι] (b : ℝ) (a : Bool) (L : ℝ) (x : ι → Space 1) :
    base b a L x = ∑ i, least b a L i x := by
  by_cases h : fits b a L x
  · obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => x i 0) univ_nonempty
    have hmin : first i x := fun j => hi j (mem_univ _)
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact (ite_eq_left hmin).symm
    intro j _ hne
    unfold least
    apply ite_eq_right
    intro hm
    have he := le_antisymm (hm i) (hmin j)
    have hx := h.2.1 j i hne
    simp [shell,he] at hx
  simp [least,base,h]

lemma least_integral (hf : Repulsive (shell b)) (a : Bool) (L : ℝ) (i : ι) :
    (∫ x : ι → Space 1, base b a L x) = Fintype.card ι * ∫ x, least b a L i x := by
  let : Nonempty ι := ⟨i⟩
  have he (j : ι) : (∫ x, least b a L j x) = ∫ x, least b a L i x := by
    apply Canon.relabel (Equiv.swap j i)
    intro x y h
    simpa only [Equiv.swap_apply_left] using
      (least_relabel (b := b) (a := a) (L := L) (Equiv.swap j i) h j)
  simp_rw [least_sum b a L]
  rw [integral_finsetSum _ (fun j _ => least_integrable hf a L j),
    sum_congr rfl (fun j _ => he j),sum_const,nsmul_eq_mul,card_univ]

end
end MayerRatios.Jacobi.Gap
