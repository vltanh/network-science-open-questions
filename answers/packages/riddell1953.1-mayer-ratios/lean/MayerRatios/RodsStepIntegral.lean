module

public import MayerRatios.RodsStepMark

@[expose] public section

namespace MayerRatios.Rods.Grid

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] {m : ℕ} {w : ℕ → ℝ}
variable (μ : Measure Axis) [IsFiniteMeasure μ] {a : Axis → ℕ}

abbrev sample (ι : Type) [Fintype ι] : Measure (ι → Axis) := Measure.pi fun _ => μ

lemma relabel [Fintype κ] (a : Axis → ℕ) (e : ι ≃ κ) (f : (ι → ℕ) → ℝ) (g : (κ → ℕ) → ℝ)
    (h : ∀ u v, (∀ i, v (e i) = u i) → g v = f u) :
    (∫ X, f (a ∘ X) ∂sample μ ι) = ∫ Y, g (a ∘ Y) ∂sample μ κ := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Axis) e
  have hp : MeasurePreserving E (sample μ ι) (sample μ κ) :=
    measurePreserving_piCongrLeft (fun _ => μ) e
  rw [← hp.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun X => (h _ _ ?_).symm)
  exact fun i => congrArg a (Equiv.piCongrLeft_apply_apply (fun _ => Axis) e X i)

lemma mark_integrable (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N : ℕ) (i : ι) :
    Integrable (fun X => marked m w N i (a ∘ X)) (sample μ ι) := by
  have hs : MeasurableSet {X : ι → Axis | a (X i) = N} :=
    measurableSet_eq_fun (ha.comp (measurable_pi_apply _)) measurable_const
  refine ((prefix_integrable (μ := μ) hw ht ha (N+1)).indicator hs).congr
    (.of_forall fun X => ?_)
  simp only [marked,Set.indicator,Function.comp_apply,Set.mem_ofPred_eq]

/-- Each label contributes the same integral at the added site. -/
lemma total_increment (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N : ℕ) (i : ι) :
    (∫ X, prefixWeight m w (N+1) (a ∘ X) ∂sample μ ι) -
      (∫ X, prefixWeight m w N (a ∘ X) ∂sample μ ι) =
      Fintype.card ι * ∫ X, marked m w N i (a ∘ X) ∂sample μ ι := by
  have he (j : ι) : (∫ X, marked m w N j (a ∘ X) ∂sample μ ι) =
      ∫ X, marked m w N i (a ∘ X) ∂sample μ ι := by
    apply relabel μ a (Equiv.swap j i)
    intro u v h
    simpa only [Equiv.swap_apply_left] using marked_relabel m w N (Equiv.swap j i) h j
  rw [← integral_sub (prefix_integrable hw ht ha _) (prefix_integrable hw ht ha _)]
  simp_rw [increment]
  rw [integral_finsetSum _ (fun j _ => mark_integrable μ hw ht ha N j),
    sum_congr rfl (fun j _ => he j),sum_const,nsmul_eq_mul,card_univ]

/-- Pinning the distinguished label gives the site mass times the averaged prefix integral. -/
lemma pin (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N : ℕ) :
    (∫ X, marked m w N none (a ∘ X) ∂sample μ (Option ι)) =
      μ.real {x | a x = N} * ∑ k ∈ range (m+1), w k *
        ∫ Y, prefixWeight m w (N-m-k) (a ∘ Y) ∂sample μ ι := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Axis)).symm
  have he : MeasurePreserving e ((sample μ ι).prod μ) (sample μ (Option ι)) :=
    ⟨e.measurable,Measure.pi_map_piOptionEquivProd (fun _ => μ)⟩
  let B := {x | a x = N}
  have hb : MeasurableSet B := measurableSet_eq_fun ha measurable_const
  let G (Y : ι → Axis) := ∑ k ∈ range (m+1), w k * prefixWeight m w (N-m-k) (a ∘ Y)
  rw [← he.integral_comp e.measurableEmbedding]
  calc
    _ = ∫ p, G p.1 * B.indicator 1 p.2 ∂(sample μ ι).prod μ := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      rw [marked_option ht]
      change (if a p.2 = N then G p.1 else 0) = _
      by_cases h : p.2 ∈ B
      · rw [Set.indicator_of_mem h,ite_eq_left (show a p.2 = N from h),Pi.one_apply,mul_one]
      rw [Set.indicator_of_notMem h,ite_eq_right (show a p.2 ≠ N from h),mul_zero]
    _ = _ := by
      rw [integral_prod_mul G (B.indicator 1),integral_indicator_one hb,mul_comm]
      unfold G
      rw [integral_finsetSum _ (fun k _ =>
        (prefix_integrable hw ht ha (N-m-k)).const_mul (w k))]
      simp_rw [integral_const_mul]
      rfl

lemma step (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N r : ℕ) :
    discrete μ m w a (N+1) (r+1) - discrete μ m w a N (r+1) =
      μ.real {x | a x = N} * ∑ k ∈ range (m+1), w k * discrete μ m w a (N-m-k) r := by
  have he (s : ℕ) : (∫ X, prefixWeight m w s (a ∘ X) ∂sample μ (Fin (r+1))) =
      ∫ X, prefixWeight m w s (a ∘ X) ∂sample μ (Option (Fin r)) :=
    relabel μ a (finSuccEquiv r) _ _ fun _ _ h => prefix_relabel m w s (finSuccEquiv r) h
  rw [discrete,discrete,← sub_div,he,he,total_increment μ hw ht ha N none,pin μ hw ht ha N,
    Fintype.card_option,Fintype.card_fin,Nat.factorial_succ,Nat.cast_mul]
  simp only [discrete,← mul_div_assoc,← sum_div]
  field_simp

end
end MayerRatios.Rods.Grid
