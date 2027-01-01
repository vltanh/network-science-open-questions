module

public import ReceiverTest.PoissonNormal

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro k
  cases k <;> simp [poissonMeasure_singleton]

lemma total_law (n : ℕ) (d : ℝ) (hd : 0 < d) :
    HasLaw (fun y => ∑ j, y j) (poissonMeasure (n*d).toNNReal) (poissonRow n d) := by
  let Y (i : Fin n) (y : Fin n → ℕ) := y i
  have hm (i) : Measurable (Y i) := measurable_pi_apply i
  have hi : iIndepFun Y (poissonRow n d) :=
    iIndepFun_pi (μ := fun _ : Fin n => poissonMeasure d.toNNReal)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs (s : Finset (Fin n)) : HasLaw (∑ i ∈ s, Y i)
      (poissonMeasure (s.card * d.toNNReal)) (poissonRow n d) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,card_empty,Nat.cast_zero,zero_mul,poisson_zero]
      exact hasLaw_dirac_iff.mpr (Eventually.of_forall fun _ => rfl)
    | @insert i s hi' ih =>
      have hiLaw : HasLaw (Y i) (poissonMeasure d.toNNReal) (poissonRow n d) :=
        (measurePreserving_eval (fun _ : Fin n => poissonMeasure d.toNNReal) i).hasLaw
      rw [sum_insert hi',add_comm,card_insert_of_notMem hi',Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      exact (hi.indepFun_finsetSum_of_notMem hm hi').hasLaw_add_poissonMeasure ih hiLaw
  have h := hs univ
  have he : (n*d).toNNReal = (n:NNReal) * d.toNNReal := by
    ext
    simp [Real.coe_toNNReal _ hd.le,Real.coe_toNNReal _ (by positivity : 0 ≤ n*d)]
  rw [he, show (fun y : Fin n → ℕ => ∑ j, y j) = ∑ i, Y i by
    funext y; simp [Y,Finset.sum_apply]]
  simpa only [card_univ,Fintype.card_fin] using h

lemma deviance_integral (d : ℝ) (hd : 0 < d) :
    Integrable (fun k : ℕ => D d k) (poissonMeasure d.toNNReal) ∧
    (∫ k : ℕ, D d k ∂poissonMeasure d.toNNReal) = phi d := by
  constructor
  · rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    have he (k : ℕ) : ‖D d k‖ = D d k := by
      rw [Real.norm_eq_abs,abs_of_nonneg (quadratic_bounds _ _ (Nat.cast_nonneg _) hd).1]
    simp_rw [he]
    exact (poissonMean d hd).2.1.summable
  · rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
    simp only [smul_eq_mul]
    rfl

lemma total_deviance (n : ℕ) (d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    Integrable (fun Y => D (n*d) (∑ j, (Y j:ℝ))) (poissonRow n d) ∧
    (∫ Y, D (n*d) (∑ j, (Y j:ℝ)) ∂poissonRow n d) ≤ 2 := by
  have hp : 0 < n*d := by positivity
  obtain ⟨hi,he⟩ := deviance_integral (n*d) hp
  have h := total_law n d hd
  have h₁ := h.integrable_comp hi
  have h₂ := h.integral_comp hi.aestronglyMeasurable
  simp only [Function.comp_def,Nat.cast_sum] at h₁ h₂
  exact ⟨h₁,h₂.trans_le (he.trans_le (phi_bounds _ hp).2)⟩

lemma sum_deviance (n : ℕ) (d : ℝ) (hd : 0 < d) :
    Integrable (poissonSum d) (poissonRow n d) ∧
    (∫ Y, poissonSum d Y ∂poissonRow n d) = n * phi d := by
  obtain ⟨hi,he⟩ := deviance_integral d hd
  have h (i : Fin n) : HasLaw (fun Y => Y i) (poissonMeasure d.toNNReal) (poissonRow n d) :=
    (measurePreserving_eval (fun _ : Fin n => poissonMeasure d.toNNReal) i).hasLaw
  have hf (i : Fin n) : Integrable (fun Y => D d (Y i)) (poissonRow n d) :=
    (h i).integrable_comp hi
  refine ⟨integrable_finsetSum _ (fun i _ => hf i),?_⟩
  unfold poissonSum
  rw [integral_finsetSum _ (fun i _ => hf i)]
  have h' (i : Fin n) : (∫ Y, D d (Y i) ∂poissonRow n d) = phi d :=
    ((h i).integral_comp hi.aestronglyMeasurable).trans he
  simp [h']

end ReceiverTest
