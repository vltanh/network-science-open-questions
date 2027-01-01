module

public import ReceiverTest.MismatchBound

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Matching

variable {n : ℕ}

lemma cell_integral (x : Fin n → ℝ) (b : ℝ) (hx : ∀ i, 0 < x i ∧ 0 < b) :
    Integrable cellError (joint x b) ∧
    (∫ ω, cellError ω ∂joint x b) =
      ∑ i, ∑ j, (∫ w, difference x b i j w ∂experiment x b) := by
  have hi (i j : Fin n) : Integrable (difference x b i j) (experiment x b) := by
    by_cases hij : i = j
    · rw [hij]
      exact (diagonal_error x b hx j).1
    exact (discrepancy x b hx i j hij).1
  have hs (i) : Integrable (fun w => ∑ j, difference x b i j w) (experiment x b) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  unfold joint
  have hm := (measurable_of_countable (cellError (n := n))).aestronglyMeasurable
    (μ := joint x b)
  constructor
  · rw [integrable_map_measure hm (measurable_of_countable _).aemeasurable]
    exact integrable_finsetSum univ (fun i _ => hs i)
  rw [integral_map (measurable_of_countable _).aemeasurable hm]
  change (∫ w, ∑ i, ∑ j, difference x b i j w ∂experiment x b) = _
  rw [integral_finsetSum _ (fun i _ => hs i)]
  exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

/-- The graph and independent Poisson cells admit a joint law with bounded expected total discrepancy. See `lem:couple`. -/
theorem poissonCoupling (x : Odds) (b : ℕ → ℝ) (hc : comparable x b) :
    ∃ R : CellRows, (∀ n, IsProbabilityMeasure (R n)) ∧ cellBounds x b R := by
  refine ⟨(fun n => joint (x n) (b n)), fun _ => inferInstance,
    joint_coupled hc, fun _ => joint_counts _ _,?_⟩
  have hp := params hc
  obtain ⟨c,C,_,hC,h⟩ := hc
  have hc' : 0 < C := by linarith
  have hb : 0 < rateBound C := by unfold rateBound; positivity
  refine ⟨1+rateBound C*C^2,by positivity,fun n => ?_⟩
  obtain ⟨hi,he⟩ := cell_integral (x n) (b n) (hp n)
  refine ⟨hi,?_⟩
  rw [he]
  by_cases hn : n = 0
  · subst n
    simp [degree]
  have hn' : 0 < (n:ℝ) := by positivity
  let d := degree x n
  let B := C*(d/n)
  obtain ⟨hq,hq',_,hbc,hx⟩ := h n (Nat.pos_of_ne_zero hn)
  have hd : 0 ≤ d := sum_nonneg fun i _ => (hp n i).1.le
  have hs : B ≤ C^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hq' hc'.le
  have hm (i) : x n i ≤ B := (hx i).2
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then x n i else 0) + rateBound C*B^2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h' : i = j
      · subst j
        rw [ite_eq_left rfl,(diagonal_error _ _ (hp n) i).2]
        exact le_add_of_nonneg_right (by positivity)
      rw [ite_eq_right h',zero_add]
      exact mismatch_bound _ _ (hp n) hbc hm hs i j h'
    _ = d + rateBound C * C^2*d^2 := by
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      rw [show (∑ i, x n i) = d from rfl]
      unfold B
      field_simp
    _ ≤ _ := by
      change d + _ ≤ _ * (d+d^2)
      nlinarith [mul_nonneg hb.le (mul_nonneg (sq_nonneg C) hd)]

end ReceiverTest
