module

public import Entrance.ForwardSort

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Fluctuation
namespace Estimates

variable {n : ℕ} {z : Fin n → ℝ} {T : ℝ}

lemma weighted (hz : ∀ i, 0 < z i) (P : Row n → Prop) [DecidablePred P]
    (hm : MeasurableSet {a | P a}) (c : ℝ) :
    Integrable (fun a => if P a then c else 0) (clocks z) ∧
    (∫ a, (if P a then c else 0) ∂clocks z) = (clocks z).real {a | P a} * c := by
  let := is_prob hz
  have he : (fun a => if P a then c else 0) = {a | P a}.indicator (fun _ => c) := by
    funext a
    by_cases h : P a <;> simp [h]
  rw [he]
  exact ⟨(integrable_const _).indicator hm, integral_indicator_const _ hm⟩

lemma tail (hz : ∀ i, 0 < z i) (hT : 0 ≤ T) (i : Fin n) :
    (clocks z).real {a | T < a i} = Real.exp (-(T*z i)) := by
  simpa [mul_comm] using joint_survival hz {i} (fun _ => T) (fun _ _ => hT)

lemma positive (hz : ∀ i, 0 < z i) : ∀ᵐ a ∂clocks z, ∀ i, 0 < a i := by
  let := is_prob hz
  refine ae_all_iff.mpr fun i => ?_
  have h : MeasurableSet {a : Row n | 0 < a i} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  apply (ae_iff_prob_eq_one (measurableSet_setOfPred.mp h)).mpr
  have h' := tail hz (T := 0) le_rfl i
  simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h'

lemma weighted_tail (hz : ∀ i, 0 < z i) (hT : 0 ≤ T) (w : Fin n → ℝ) :
    Integrable (fun a => ∑ i, if T < a i then w i else 0) (clocks z) ∧
    (∫ a, (∑ i, if T < a i then w i else 0) ∂clocks z) =
      ∑ i, w i * Real.exp (-(T*z i)) := by
  have hi := fun i => weighted hz (fun a => T < a i)
    (measurableSet_lt measurable_const (measurable_pi_apply _)) (w i)
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact sum_congr rfl fun i _ => by rw [(hi i).2, tail hz hT i, mul_comm]

def leftover (z a : Fin n → ℝ) (T : ℝ) :=
  ∑ i, if T < a i then z i else 0

def center (z : Fin n → ℝ) (T : ℝ) :=
  ∑ i, z i * Real.exp (-(T*z i))

def pair (z a : Fin n → ℝ) (T : ℝ) (i j : Fin n) :=
  if T < a i ∧ T < a j then z i * z j else 0

lemma pair_bound (hz : ∀ i, 0 < z i) (hT : 0 ≤ T) (i j : Fin n) :
    Integrable (fun a => pair z a T i j) (clocks z) ∧
    (∫ a, pair z a T i j ∂clocks z) ≤
      (if i = j then z i ^ 2 * Real.exp (-(T*z i)) else 0) +
        z i * Real.exp (-(T*z i)) * (z j * Real.exp (-(T*z j))) := by
  have H (l : Fin n) : MeasurableSet {a : Row n | T < a l} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have h := weighted hz (fun a => T < a i ∧ T < a j) ((H i).inter (H j)) (z i*z j)
  refine ⟨h.1, ?_⟩
  unfold pair
  rw [h.2]
  by_cases hij : i = j
  · subst j
    simp only [and_self, ite_true, tail hz hT]
    nlinarith [sq_nonneg (z i * Real.exp (-(T*z i)))]
  · have he : (clocks z).real {a | T < a i ∧ T < a j} =
        Real.exp (-(T*z i)) * Real.exp (-(T*z j)) := by
      rw [← Real.exp_add, ← neg_add]
      simpa [hij,mul_comm] using joint_survival hz {i,j} (fun _ => T) (fun _ _ => hT)
    rw [he, ite_eq_right hij]
    exact le_of_eq (by ring)

lemma square_bound (hz : ∀ i, 0 < z i) (hT : 0 ≤ T) :
    Integrable (fun a => (leftover z a T)^2) (clocks z) ∧
    (∫ a, (leftover z a T)^2 ∂clocks z) ≤ meanSquareTail z T + center z T ^ 2 := by
  have he : (fun a => (leftover z a T)^2) = (fun a => ∑ i, ∑ j, pair z a T i j) := by
    ext a
    rw [leftover, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold pair
    split_ifs <;> simp_all
  rw [he]
  have hi (i : Fin n) := integrable_finsetSum univ fun j _ => (pair_bound hz hT i j).1
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),center,sq,sum_mul,meanSquareTail,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (pair_bound hz hT i j).1),mul_sum]
  exact (sum_le_sum fun j _ => (pair_bound hz hT i j).2).trans_eq (by
    rw [sum_add_distrib]
    simp)

end Estimates
end Forward
end Entrance
