module

public import Entrance.ForwardMoment

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Fluctuation
namespace Estimates

variable {n k : ℕ} {z : Fin n → ℝ} {T : ℝ}

lemma interval {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (expMeasure r).real (Set.Ioc u (u+v)) ≤ v*r := by
  let := isProbabilityMeasure_expMeasure hr
  have he : Set.Ioc u (u+v) = Set.Iic (u+v) \ Set.Iic u := by ext; simp [and_comm]
  rw [he,measureReal_sdiff (Set.Iic_subset_Iic.mpr (le_add_of_nonneg_right hv))
    measurableSet_Iic,← cdf_eq_real,← cdf_eq_real,
    cdf_expMeasure_eq hr,cdf_expMeasure_eq hr,ite_eq_left hu,
    ite_eq_left (add_nonneg hu hv)]
  have h₁ : 0 ≤ 1-Real.exp (-(v*r)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity))
  have h₂ : Real.exp (-(u*r)) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
  calc
    _ = Real.exp (-(u*r)) * (1 - Real.exp (-(v*r))) := by
      rw [mul_sub,mul_one,← Real.exp_add]
      ring_nf
    _ ≤ 1 - Real.exp (-(v*r)) := mul_le_of_le_one_left h₁ h₂
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-(v*r))]

lemma double_bin (hz : ∀ i, 0 < z i) (hT : 0 < T) (j : Fin k)
    {i l : Fin n} (hil : i ≠ l) :
    (clocks z).real {a | inBin T k j (a i) ∧ inBin T k j (a l)} ≤
      T/k * z i * (T/k * z l) := by
  let := fun i => isProbabilityMeasure_expMeasure (hz i)
  let S := Set.Ioc (lower T k j) (levels T k j)
  have he : {a : Row n | inBin T k j (a i) ∧ inBin T k j (a l)} =
      (↑({i,l} : Finset (Fin n)) : Set (Fin n)).pi (fun _ => S) := by
    ext a
    simp only [Set.mem_pi,mem_coe,mem_insert,mem_singleton,Set.mem_ofPred_eq]
    simp
    rfl
  have hm (b : Fin n) : (marginals z b).real S ≤ T/k * z b := by
    unfold S
    rw [levels_eq]
    exact interval (hz b) (lower_nonneg hT j) (by positivity)
  rw [he,measureReal_def,clocks,Measure.pi_pi_finset,ENNReal.toReal_prod,
    prod_insert (by simpa using hil),prod_singleton]
  exact mul_le_mul (hm i) (hm l) measureReal_nonneg (mul_nonneg (by positivity) (hz i).le)

def cost (z a : Row n) (T : ℝ) (k : ℕ) (j : Fin k) (i l : Fin n) :=
  if i ≠ l ∧ inBin T k j (a i) ∧ inBin T k j (a l) then z i * z l else 0

lemma cost_bound (hz : ∀ i, 0 < z i) (hT : 0 < T) (j : Fin k) (i l : Fin n) :
    Integrable (fun a => cost z a T k j i l) (clocks z) ∧
    (∫ a, cost z a T k j i l ∂clocks z) ≤ (T/k)^2 * z i^2 * z l^2 := by
  let := is_prob hz
  by_cases hil : i = l
  · simp only [hil,cost,ne_eq,not_true_eq_false,false_and,ite_false,integral_zero]
    exact ⟨integrable_zero _ _ _,by positivity⟩
  have hm (i : Fin n) : MeasurableSet {a : Row n | inBin T k j (a i)} :=
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  simp only [cost,ne_eq,hil,not_false_eq_true,true_and]
  have h := weighted hz (fun a => inBin T k j (a i) ∧ inBin T k j (a l))
    ((hm i).inter (hm l)) (z i * z l)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact (mul_le_mul_of_nonneg_right (double_bin hz hT j hil)
    (mul_nonneg (hz i).le (hz l).le)).trans_eq (by ring)

lemma mean_collisions (hz : ∀ i, 0 < z i) (hT : 0 < T) (hk : 0 < k) :
    Integrable (fun a => collisions z a T k) (clocks z) ∧
    (∫ a, collisions z a T k ∂clocks z) ≤ T^2/k * (∑ i, z i ^ 2)^2 := by
  have h₁ (j : Fin k) (i : Fin n) := integrable_finsetSum univ fun l _ =>
    (cost_bound hz hT j i l).1
  have h₂ (j : Fin k) := integrable_finsetSum univ fun i _ => h₁ j i
  change Integrable (fun a => ∑ j : Fin k, ∑ i, ∑ l, cost z a T k j i l) (clocks z) ∧
    (∫ a, (∑ j : Fin k, ∑ i, ∑ l, cost z a T k j i l) ∂clocks z) ≤ _
  refine ⟨integrable_finsetSum _ (fun j _ => h₂ j),?_⟩
  rw [integral_finsetSum _ (fun j _ => h₂ j)]
  calc
    _ ≤ ∑ _j : Fin k, ∑ i, ∑ l, (T/k)^2 * z i^2 * z l^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [integral_finsetSum _ (fun i _ => h₁ j i)]
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun l _ => (cost_bound hz hT j i l).1)]
      exact sum_le_sum fun l _ => (cost_bound hz hT j i l).2
    _ = _ := by
      simp only [← mul_sum,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

end Estimates
end Forward
end Entrance
