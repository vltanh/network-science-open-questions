module

public import ReceiverTest.DirectedDraw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

private lemma point_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro k
  cases k <;> simp [poissonMeasure_singleton]

variable {n : ℕ} (x : Fin n → ℝ)

def matrixLaw := Measure.pi fun p : Sites n => poissonMeasure (x p.1).toNNReal
instance : IsProbabilityMeasure (matrixLaw x) := by unfold matrixLaw; infer_instance

lemma poisson_matrix_sum (hx : ∀ i, 0 ≤ x i) (g : Fin n → Sites n)
    (hg : Function.Injective g) :
    HasLaw (fun Y => ∑ i, Y (g i)) (poissonMeasure (∑ i, x (g i).1).toNNReal) (matrixLaw x) := by
  let r := fun p : Sites n => (x p.1).toNNReal
  let X := fun i (Y : Sites n → ℕ) => Y (g i)
  have hm (i) : Measurable (X i) := measurable_pi_apply _
  have h : iIndepFun (fun i (Y : Sites n → ℕ) => Y i) (matrixLaw x) :=
    iIndepFun_pi (μ := fun i => poissonMeasure (r i))
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi : iIndepFun X (matrixLaw x) := h.precomp hg
  have hs (s : Finset (Fin n)) : HasLaw (∑ i ∈ s, X i)
      (poissonMeasure (∑ i ∈ s, r (g i))) (matrixLaw x) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty,point_zero]
      exact hasLaw_dirac_iff.mpr (Eventually.of_forall fun _ => rfl)
    | @insert i s hi' ih =>
      have he : HasLaw (X i) (poissonMeasure (r (g i))) (matrixLaw x) :=
        (measurePreserving_eval (fun p => poissonMeasure (r p)) (g i)).hasLaw
      rw [sum_insert hi',sum_insert hi',add_comm,add_comm (r (g i))]
      exact (hi.indepFun_finsetSum_of_notMem hm hi').hasLaw_add_poissonMeasure ih he
  have hsum : (∑ i, x (g i).1).toNNReal = ∑ i, r (g i) := by
    ext
    simp only [r,NNReal.coe_sum,Real.coe_toNNReal _ (hx _),
      Real.coe_toNNReal _ (sum_nonneg (s := univ) fun i _ => hx (g i).1)]
  rw [hsum, show (fun Y : Sites n → ℕ => ∑ i, Y (g i)) = ∑ i, X i by
    funext y; simp only [Finset.sum_apply,X]]
  exact hs univ

lemma matrix_rows (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    HasLaw (fun Y => ∑ j, Y (i,j)) (poissonMeasure (n*x i).toNNReal) (matrixLaw x) := by
  simpa using poisson_matrix_sum x hx (fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)

lemma matrix_cols (hx : ∀ i, 0 ≤ x i) (j : Fin n) :
    HasLaw (fun Y => ∑ i, Y (i,j)) (poissonMeasure (∑ i, x i).toNNReal) (matrixLaw x) :=
  poisson_matrix_sum x hx (fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)

lemma matrix_columns (hx : ∀ i, 0 ≤ x i) :
    (matrixLaw x).map (fun Y j => ∑ i, Y (i,j)) = poissonRow n (∑ i, x i) := by
  let D := fun j : Fin n => univ.image (fun i : Fin n => (i,j))
  have hd (i j) (h : i ≠ j) : Disjoint (D i) (D j) := by
    rw [disjoint_left]
    rintro p hp hp'
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    obtain ⟨t,_,he⟩ := mem_image.mp hp'
    exact h (congrArg Prod.snd he).symm
  let Y := fun (j : Fin n) (w : Sites n → ℕ) => ∑ i, w (i,j)
  have hi : iIndepFun Y (matrixLaw x) := by
    refine product_blocks _ D hd _ ?_
    intro j u v h
    exact sum_congr rfl fun i _ => h (i,j) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  refine (hi.map_fun_eq_pi_map (fun i => (measurable_of_countable _).aemeasurable)).trans ?_
  unfold poissonRow
  exact congrArg Measure.pi (funext fun j => (matrix_cols x hx j).map_eq)

end Matching

end ReceiverTest
