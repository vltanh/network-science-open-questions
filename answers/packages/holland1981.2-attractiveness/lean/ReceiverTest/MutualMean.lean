module

public import ReceiverTest.FluctuationMean
public import ReceiverTest.CoupledLaw
public import ReceiverTest.DyadMean

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

open Matching

variable {n : ℕ} (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hl : coupled x b (aggregate R))

private lemma both_mean (hc : comparable x b) (hl : coupled x b (aggregate R)) (i j : Fin n) :
    Integrable (fun ω => both ω.1 i j) (R n) ∧
    (∫ ω, both ω.1 i j ∂R n) ≤ b n*x n i*x n j := by
  obtain ⟨hi,hb⟩ := params hc n i
  have hj := (params hc n j).1
  by_cases h : i = j
  · subst j
    simp only [both,arc,ite_true,zero_mul,integral_zero]
    exact ⟨integrable_zero _ _ _,by positivity⟩
  let S := {ω : CellRow n | ω.1 i j = true ∧ ω.1 j i = true}
  have hs : MeasurableSet S := (Set.to_countable S).measurableSet
  have he : (fun ω : CellRow n => both ω.1 i j) = S.indicator (1 : CellRow n → ℝ) := by
    funext ω
    simp only [both,arc,ite_eq_right h,ite_eq_right (Ne.symm h),Set.indicator,S,
      Set.mem_ofPred_eq,Pi.one_apply]
    cases ω.1 i j <;> cases ω.1 j i <;> simp
  have hw : (R n).real S = dyadWeight (x n i) (x n j) (b n) true true := by
    have h' := (hl n).2.1 i j h true true
    rw [aggregate,map_real] at h'
    exact h'
  rw [he,integral_indicator_one hs,hw]
  refine ⟨(integrable_const 1).indicator hs,?_⟩
  have hp := mul_pos (mul_pos hb hi) hj
  exact div_le_self hp.le (by linarith)

lemma mutual_mean (hc : comparable x b) (hl : coupled x b (aggregate R)) (n : ℕ) :
    Integrable (fun ω => mutualCount ω.1) (R n) ∧
    (∫ ω, mutualCount ω.1 ∂R n) ≤ b n*(degree x n)^2 := by
  have hi := both_mean (n := n) x b R hc hl
  have hs (i) := integrable_finsetSum univ (fun j _ => (hi i j).1)
  refine ⟨(integrable_finsetSum univ (fun i _ => hs i)).div_const 2,?_⟩
  have h₀ : (∫ ω, mutualCount ω.1 ∂R n) =
      (∑ i, ∑ j, ∫ ω, both ω.1 i j ∂R n)/2 := by
    change (∫ ω, (∑ i, ∑ j, both ω.1 i j)/2 ∂R n) = _
    rw [integral_div,integral_finsetSum univ (fun i _ => hs i)]
    exact congrArg (·/2) (sum_congr rfl fun i _ =>
      integral_finsetSum univ fun j _ => (hi i j).1)
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => (hi i j).2
  simp only [← mul_sum, ← sum_mul] at h₁
  have h₃ := integral_nonneg (μ := R n) (f := fun ω => mutualCount ω.1)
    (fun ω => mutual_nonneg ω.1)
  unfold degree
  linarith

lemma tail_mean (hc : comparable x b) (hr : cellBounds x b R)
    (hn : 0 < n) {C K B : ℝ} (hB : 1 ≤ B) (hC : 0 < C) (hK : 0 < K)
    (hb : b n ≤ C) (hu : ∀ i, n*x n i ≤ B) (hv : degree x n ≤ B)
    (he : Integrable cellError (R n) ∧
      (∫ ω, cellError ω ∂R n) ≤ K*(degree x n+(degree x n)^2)) :
    Integrable (tailControl (x n)) (R n) ∧
      (∫ ω, tailControl (x n) ω ∂R n) ≤ (2*K+C+82)*B^3 := by
  obtain ⟨hi,hm⟩ := mutual_mean x b R hc hr.1 n
  obtain ⟨hj,hf⟩ := fluctuation_bound (R n) (x n) (hr.2.1 n) hn
    (fun i => (params hc n i).1) hB hu hv
  refine ⟨(he.1.add hi).add hj,?_⟩
  have hz : Integrable (fun ω => cellError ω + mutualCount ω.1) (R n) := he.1.add hi
  unfold tailControl
  rw [integral_add hz hj,integral_add he.1 hi]
  have hh : (degree x n)^2 ≤ B^3 := (pow_le_pow_left₀ (degree_pos hc hn).le hv 2).trans
    (pow_le_pow_right₀ hB (by norm_num))
  have hd := hv.trans (le_self_pow₀ hB (by norm_num : (3:ℕ) ≠ 0))
  have h₁ := mul_le_mul hb hh (sq_nonneg _) hC.le
  linarith only [hm,hf,he.2,h₁,mul_le_mul_of_nonneg_left (add_le_add hd hh) hK.le]

end Margins

end ReceiverTest
