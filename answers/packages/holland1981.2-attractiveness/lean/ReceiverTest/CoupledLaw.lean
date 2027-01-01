module

public import ReceiverTest.MatrixPoisson
public import ReceiverTest.DyadLaw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

lemma params {x : Odds} {b : ℕ → ℝ} (h : comparable x b) (n : ℕ) (i : Fin n) :
    0 < x n i ∧ 0 < b n := by
  obtain ⟨c,C,hc,_,h'⟩ := h
  obtain ⟨hq,_,hb,_,hi⟩ := h' n (Nat.zero_lt_of_lt i.isLt)
  exact ⟨(mul_pos hc hq).trans_le (hi i).1,hc.trans_le hb⟩

variable {n : ℕ} (x : Fin n → ℝ) (b : ℝ)

lemma counts_law : (experiment x b).map counts = matrixLaw x := by
  have hi : iIndepFun (fun e (ω : Draws n) => counts ω e) (experiment x b) :=
    iIndepFun_pi (μ := laws x b) (X := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)
  refine (hi.map_fun_eq_pi_map (fun i => (measurable_of_countable _).aemeasurable)).trans ?_
  unfold matrixLaw
  refine congrArg Measure.pi (funext fun i => ?_)
  have h := (measurePreserving_eval (laws x b) i).map_eq
  exact (Measure.map_map measurable_fst (measurable_pi_apply _)).symm.trans
    ((congrArg (Measure.map Prod.fst) h).trans (draw_count _ _ _))

lemma joint_counts : (joint x b).map Prod.snd = matrixLaw x := by
  rw [joint,Measure.map_map measurable_snd (measurable_of_countable _)]
  exact counts_law x b

lemma joint_columns (hx : ∀ i, 0 ≤ x i) :
    (withCols x b).map Prod.snd = poissonRow n (∑ i, x i) := by
  rw [withCols,Measure.map_map measurable_snd (measurable_of_countable _)]
  refine Eq.trans ?_ (matrix_columns x hx)
  rw [← counts_law x b,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

lemma dyad_map :
    iIndepFun (fun e : Pair n => fun ω : Row n =>
      (ω.1 e.val.1 e.val.2,ω.1 e.val.2 e.val.1)) (withCols x b) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => (measurable_of_countable _).aemeasurable)]
  unfold withCols
  simp only [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact (dyad_independent x b).map_fun_eq_pi_map (fun _ => (measurable_of_countable _).aemeasurable)

lemma joint_coupled {x : Odds} {b : ℕ → ℝ} (hc : comparable x b) :
    coupled x b (aggregate fun n => joint (x n) (b n)) := by
  intro n
  rw [aggregate_joint]
  refine ⟨dyad_map _ _, ?_, joint_columns _ _ (fun i => (params hc n i).1.le)⟩
  intro i j h u v
  rw [withCols,map_real]
  exact cell_dyad (x n) (b n) (params hc n) i j h u v

end Matching

end ReceiverTest
