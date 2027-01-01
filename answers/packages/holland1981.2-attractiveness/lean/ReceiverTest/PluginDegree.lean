module

public import ReceiverTest.ScoreCoordinates
public import ReceiverTest.DyadMean
public import ReceiverTest.Stochastic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace LargeDegree

open Score

variable {n : ℕ} {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

def size (s : State) : ℝ := (if s.1 then 1 else 0) + (if s.2 then 1 else 0)

lemma size_sq (s : State) : (size s)^2 ≤ 2*size s := by
  rcases s with ⟨_ | _,_ | _⟩ <;> norm_num [size]

lemma count_sum (A : Digraph n) : arcCount A = ∑ e, size (draw A e) := by
  have ho : arcCount A = off (arc A) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij,arc]
  rw [ho, ← pair_sum]
  refine sum_congr rfl fun e _ => ?_
  simp [arc, e.property.ne, e.property.ne', size, draw]
  rfl

/-- The variance of the number of arcs is at most twice its mean. -/
lemma count_variance (hl : coupled x b P) (n : ℕ) :
    Var[fun ω => arcCount ω.1; P n] ≤ 2 * ∫ ω, arcCount ω.1 ∂P n := by
  let X (e : Pair n) (ω : Row n) := size (draw ω.1 e)
  have hi : iIndepFun X (P n) := (hl n).1.comp (fun _ => size)
    (fun _ => measurable_of_countable _)
  have hm (e) : MemLp (X e) 2 (P n) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_graph (P n) (fun A => (size (draw A e))^2))
  have hs : (fun ω : Row n => arcCount ω.1) = ∑ e, X e := by
    ext ω
    rw [Finset.sum_apply]
    exact count_sum _
  rw [hs, IndepFun.variance_sum (fun e _ => hm e)
    (fun i _ j _ hij => hi.indepFun hij), Finset.sum_fn, integral_finsetSum _
      (fun e _ => (hm e).integrable (by norm_num)), mul_sum]
  refine sum_le_sum fun e _ => ?_
  apply (variance_le_expectation_sq (hm e).aestronglyMeasurable).trans
  rw [← integral_const_mul]
  exact integral_mono (hm e).integrable_sq
    (((hm e).integrable (by norm_num)).const_mul _) (fun _ => size_sq _)

/-- Squared error of the observed mean degree about its exact dyad expectation. -/
lemma sample_variance (hl : coupled x b P) (n : ℕ) :
    (∫ ω, (sampleDegree ω.1 - expectedDegree (P n))^2 ∂P n) ≤ 2*expectedDegree (P n)/n := by
  have h := count_variance hl n
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable] at h
  simp only [sampleDegree, expectedDegree, ← sub_div, div_pow, integral_div]
  convert div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ)) using 1
  ring

lemma sample_tail (hl : coupled x b P) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (P n).real {ω | u < |sampleDegree ω.1 - expectedDegree (P n)|} ≤
      (2*expectedDegree (P n)/n)/u^2 := by
  apply (markov_square (P n) (fun ω => sampleDegree ω.1 - expectedDegree (P n)) u hu
    (integrable_graph (P n) (fun A => (sampleDegree A - expectedDegree (P n))^2))).trans
  exact div_le_div_of_nonneg_right (sample_variance hl n) (sq_nonneg _)

lemma large_event (hl : coupled x b P) {C d : ℝ} (hd : 0 < d)
    (hn : 0 < n) (he : expectedDegree (P n) ≤ C*d) :
    (P n).real {ω | d/Real.sqrt n < |sampleDegree ω.1 - expectedDegree (P n)|} ≤ 2*C/d := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (sample_tail hl n (u := d/Real.sqrt n) (by positivity)).trans
  rw [div_pow, Real.sq_sqrt hn'.le]
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hn'.le) (by positivity)).trans_eq
  field_simp

end LargeDegree
end ReceiverTest
