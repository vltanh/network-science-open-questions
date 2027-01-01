module

public import ReceiverTest.ColumnIncrement
public import Mathlib.Probability.Moments.Variance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching
open scoped ProbabilityTheory

def varianceFactor (C : ℝ) := diagonalFactor C + 2*jumpFactor C

variable {n : ℕ} {x : Fin n → ℝ} {b C r : ℝ}

namespace Control

variable (h : Control x b C r)

include h

lemma jump_nonneg : 0 ≤ jumpFactor C := by
  have h₀ := h.factor
  have hp := budget_pos C
  unfold jumpFactor
  positivity

lemma column_mem (j : Fin n) : MemLp (columnValue x b j) 2 (experiment x b) :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
    (h.mixed_square j univ).integrable

lemma jump_mem (i j : Fin n) :
    MemLp (columnValue x b j - absentValue x b i j) 2 (experiment x b) :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
    (h.jump_square i j).integrable

lemma absent_mem (i j : Fin n) : MemLp (absentValue x b i j) 2 (experiment x b) := by
  have hm := (h.column_mem j).sub (h.jump_mem i j)
  rwa [sub_sub_cancel] at hm

lemma jump_variance (i j : Fin n) :
    Var[columnValue x b j - absentValue x b i j; experiment x b] ≤ jumpFactor C*x i/r^4 :=
  (variance_le_expectation_sq (h.jump_mem i j).aestronglyMeasurable).trans
    (h.jump_square i j).estimate

lemma cross_bound (i j : Fin n) (hij : i ≠ j) :
    cov[columnValue x b i,columnValue x b j;experiment x b] ≤
      jumpFactor C*x i/r^4 + jumpFactor C*x j/r^4 := by
  have h₁ := ((supports_absent x b j i).indep (supports_value x b j)
      (separated_columns hij (notMem_erase _ _)) x b).covariance_eq_zero
        (h.absent_mem j i) (h.column_mem j)
  have h₂ := ((supports_absent x b i j).indep (supports_value x b i)
      (separated_columns hij.symm (notMem_erase _ _)) x b).symm.covariance_eq_zero
        (h.column_mem i) (h.absent_mem i j)
  have h₃ := ((supports_absent x b j i).indep (supports_absent x b i j)
      (separated_columns hij (notMem_erase _ _)) x b).covariance_eq_zero
        (h.absent_mem j i) (h.absent_mem i j)
  have hp := variance_nonneg
    ((columnValue x b i - absentValue x b j i) - (columnValue x b j - absentValue x b i j))
    (experiment x b)
  rw [variance_sub (h.jump_mem j i) (h.jump_mem i j),
    covariance_sub_sub (h.column_mem i) (h.absent_mem j i) (h.column_mem j) (h.absent_mem i j),
    h₁,h₂,h₃] at hp
  have h₄ := variance_nonneg (columnValue x b i - absentValue x b j i) (experiment x b)
  have h₅ := variance_nonneg (columnValue x b j - absentValue x b i j) (experiment x b)
  linarith only [hp,h₄,h₅,h.jump_variance i j,h.jump_variance j i]

lemma variance_bound :
    Var[∑ j, columnValue x b j;experiment x b] ≤ varianceFactor C*n/r^2 := by
  have hr := h.rpos
  let v := fun i => jumpFactor C*x i/r^4
  have hp (i) : 0 ≤ v i := div_nonneg (mul_nonneg h.jump_nonneg (h.hx i).1.le) (by positivity)
  have he : ∑ i, v i = jumpFactor C/r^2 := by
    unfold v
    rw [← sum_div,← mul_sum,← h.total]
    field_simp
  rw [variance_sum h.column_mem]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then diagonalFactor C/r^2 else 0) + v i + v j) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, covariance_self (h.column_mem i).aemeasurable]
        have h₀ : Var[columnValue x b i;experiment x b] ≤ diagonalFactor C/r^2 :=
          (variance_le_expectation_sq (h.column_mem i).aestronglyMeasurable).trans
            (h.mixed_square i univ).estimate
        linarith [hp i]
      rw [ite_eq_right hij,zero_add]
      exact h.cross_bound i j hij
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,← mul_sum,he]
      unfold varianceFactor
      ring

end Control

end ColumnCenter

end ReceiverTest
