module

public import ReceiverTest.ColumnMoments
public import ReceiverTest.SameGraph

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ}

def centeredSquare (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) :=
  (columnRemainder x b A - n*(phi (∑ i, x i)-1))^2

lemma to_observations (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (n : ℕ) :
    (∫ w, centeredSquare (x n) (b n) w.1 ∂P n) =
    ∫ w, centeredSquare (x n) (b n) (observation (x n) (b n) w) ∂experiment (x n) (b n) := by
  let Q := fun m => withCols (x m) (b m)
  have hQ : ∀ m, IsProbabilityMeasure (Q m) := fun _ => inferInstance
  have hq : graphNull x b Q := by
    intro m
    have h := joint_coupled hc m
    rw [aggregate_joint] at h
    exact ⟨h.1,h.2.1⟩
  have he := same_graph hl hq n
  have hs (μ : Measure (Row n)) :
      (∫ w, centeredSquare (x n) (b n) w.1 ∂μ) =
      ∫ A, centeredSquare (x n) (b n) A ∂μ.map observed := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [centeredSquare,observed_remainder]
  rw [hs (P n),he,← hs (Q n)]
  unfold Q withCols
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

lemma Control.square_bound {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)
    (hl : 4*Real.log n ≤ r) :
    (∫ w, centeredSquare x b (observation x b w) ∂experiment x b) ≤ finalFactor C*n/r := by
  have hr := h.rpos
  have he : (r^3)^2 = (∑ i, x i)^3 := by rw [← h.total];ring
  by_cases ht : (∑ i, x i)^3 ≤ (n:ℝ)^2
  · have h₁ : r^3 ≤ (n:ℝ) := le_of_sq_le_sq (he.trans_le ht) (Nat.cast_nonneg _)
    have h₂ (w : Draws n) :
        columnRemainder x b (observation x b w) = (∑ j, columnValue x b j) w := by
      simp only [columnRemainder,ite_eq_left ht,centered_eq,Finset.sum_apply,
        columnValue,mixed,summand,mem_univ,ite_true]
    unfold centeredSquare
    simp only [h₂]
    exact h.intermediate hl h₁
  have h₁ : (n:ℝ) ≤ r^3 :=
    le_of_sq_le_sq ((le_of_not_ge ht).trans_eq he.symm) (by positivity)
  simp only [centeredSquare,columnRemainder,ite_eq_right ht,zero_sub,neg_sq,
    integral_const,probReal_univ,one_smul]
  exact h.high_bias h₁

lemma log_scale {n : ℕ} {d : ℝ} (hl : 2 ≤ Real.log n) (hd : Real.log n^10 ≤ d) :
    1 ≤ Real.sqrt d ∧ 4*Real.log n ≤ Real.sqrt d := by
  have h₁ : 1 ≤ Real.log n := by linarith
  have h₂ : 4*Real.log n ≤ Real.log n^5 := by
    have h₃ : (2:ℝ)^4 ≤ Real.log n^4 := pow_le_pow_left₀ (by norm_num) hl 4
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h₄ : Real.log n^5 ≤ Real.sqrt d := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [← pow_mul,Real.sq_sqrt (by linarith [show 0 ≤ Real.log n ^ 10 by positivity] : 0 ≤ d)]
    exact hd
  exact ⟨by linarith,h₂.trans h₄⟩

end ColumnCenter

end ReceiverTest
