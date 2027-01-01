module

public import ReceiverTest.GoodMargins

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

def mutualSignal (x : Fin n → ℝ) (b : ℝ) (e : Pair n) (s : State) :=
  (if s = (true,true) then (1:ℝ) else 0) - weight x b e (true,true)

def mutualVector (x : Fin n → ℝ) (b : ℝ) : E n :=
  WithLp.toLp 2 fun z => Real.sqrt (weight x b z.1 z.2) * mutualSignal x b z.1 z.2

lemma expected_eq (x : Fin n → ℝ) (b : ℝ) :
    expectedMut x b = ∑ e, weight x b e (true,true) := by
  rw [expectedMut, ← pair_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  have he (x y : ℝ) : muProb x y b = muProb y x b := by unfold muProb denom; ring
  rw [← he (x e.val.1) (x e.val.2), add_self_div_two]
  rfl

lemma mutual_eq (A : Digraph n) :
    mutualCount A = ∑ e, if draw A e = (true,true) then (1:ℝ) else 0 := by
  have he : (∑ i, ∑ j, arc A i j * arc A j i) = off (fun i j => arc A i j * arc A j i) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij, arc]
  rw [mutualCount, he, ← pair_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm (arc A e.val.2 e.val.1), add_self_div_two]
  unfold draw
  cases h : A e.val.1 e.val.2 <;> cases h' : A e.val.2 e.val.1 <;>
    simp [arc, h, h', e.property.ne, e.property.ne']

lemma linear_eq (x : Fin n → ℝ) (b : ℝ) (w : Effects n) :
    linearMut x b w = ∑ e, weight x b e (true,true) * value x b w e (true,true) := by
  rw [linearMut, ← pair_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  have he (x y u v : ℝ) : muSlope x y b u v = muSlope y x b v u := by
    unfold muSlope muProb denom
    ring
  rw [← he (x e.val.1) (x e.val.2), add_self_div_two]
  rfl

lemma signal_sum (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) :
    ∑ e, mutualSignal x b e (draw A e) = mutualCount A - expectedMut x b := by
  simp only [mutualSignal, sum_sub_distrib, mutual_eq, expected_eq]

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma mass_upper (e : Pair n) : weight x b e (true,true) ≤ 1 :=
  (single_le_sum (f := weight x b e) (fun s _ => (H.params.weight_pos e s).le)
    (mem_univ (true,true))).trans_eq (H.params.weight_sum e)

lemma mass_product (e : Pair n) : weight x b e (true,true) ≤ C*x e.val.1*x e.val.2 := by
  have hb := H.params.bpos
  have hi := H.params.pos e.val.1
  have hj := H.params.pos e.val.2
  change muProb (x e.val.1) (x e.val.2) b ≤ _
  unfold muProb denom
  have ht : 0 < b*x e.val.1*x e.val.2 := by positivity
  apply (div_le_self ht.le (by linarith only [hi,hj,ht])).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H.params.2.2.2.2.2.1 hi.le) hj.le

lemma mass_total : ∑ e, weight x b e (true,true) ≤ C*d^2 := by
  have hC := H.Cpos
  have ht (i j) : 0 ≤ C*x i*x j :=
    mul_nonneg (mul_nonneg hC.le (H.params.pos i).le) (H.params.pos j).le
  calc
    _ ≤ off (fun i j => C*x i*x j) := by
      rw [← pair_sum]
      exact sum_le_sum fun e _ => (H.mass_product e).trans (le_add_of_nonneg_right (ht _ _))
    _ ≤ ∑ i, ∑ j, C*x i*x j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split <;> [exact ht _ _; exact le_rfl]
    _ = _ := by
      simp only [← mul_sum, H.degree, ← sum_mul]
      ring

lemma signal_center (e : Pair n) : ∑ s, weight x b e s * mutualSignal x b e s = 0 := by
  simp only [mutualSignal, mul_sub, sum_sub_distrib, ← sum_mul, H.params.weight_sum,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, one_mul, sub_self]

lemma signal_abs (e : Pair n) (s : State) : |mutualSignal x b e s| ≤ d := by
  have ht := H.mass_upper e
  have hp := H.params.weight_pos e (true,true)
  unfold mutualSignal
  apply le_trans _ H.one_le_d
  rw [abs_le]
  split <;> constructor <;> linarith

lemma signal_variance :
    ∑ e, ∑ s, weight x b e s * (mutualSignal x b e s)^2 ≤ scale c C * d^2 := by
  apply le_trans _ (H.mass_total.trans (mul_le_mul_of_nonneg_right H.scale_C (sq_nonneg d)))
  refine sum_le_sum fun e _ => ?_
  let m := weight x b e (true,true)
  let u := fun s : State => if s = (true,true) then (1:ℝ) else 0
  have he (s) : weight x b e s * (mutualSignal x b e s)^2 =
      (1-2*m)*(weight x b e s * u s) + m^2*weight x b e s := by
    unfold mutualSignal u m
    split <;> ring
  have hu : ∑ s, weight x b e s * u s = m := by
    simp [u, m, mul_ite]
  simp only [he, sum_add_distrib, ← mul_sum, hu, H.params.weight_sum]
  change _ ≤ m
  nlinarith [sq_nonneg m]

lemma signal_inner (e : Pair n) (s : State) :
    ⟪atom x b e s,mutualVector x b⟫ = mutualSignal x b e s := by
  rw [atom, EuclideanSpace.inner_single_left, conj_trivial]
  change 1 / Real.sqrt (weight x b e s) *
    (Real.sqrt (weight x b e s) * mutualSignal x b e s) = _
  have hp := Real.sqrt_pos.mpr (H.params.weight_pos e s)
  field_simp

lemma signal_norm : ‖mutualVector x b‖^2 ≤ scale c C*d^2 := by
  rw [← H.atom_variance]
  simp only [H.signal_inner]
  exact H.signal_variance

lemma signal_design (w : Effects n) :
    ⟪mutualVector x b, design x b w⟫ = linearMut x b w := by
  rw [← H.atom_inner, Fintype.sum_prod_type, linear_eq]
  refine sum_congr rfl fun e _ => ?_
  have hm := (value_moments H.params w e).1
  simp only [H.signal_inner, atom_inner_design H.params, mutualSignal]
  let m := weight x b e (true,true)
  have he (s) : weight x b e s * ((if s = (true,true) then 1 else 0) - m) * value x b w e s =
      (if s = (true,true) then weight x b e s * value x b w e s else 0) -
        m * (weight x b e s * value x b w e s) := by split <;> ring
  dsimp [m] at he
  simp only [he, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum, hm, mul_zero,
    sub_zero]

variable [IsProbabilityMeasure μ]

lemma mutual_event :
    Likely μ (cost n) (fun ω =>
      |mutualCount ω.1 - expectedMut x b| ≤ d^2 * (radius n d)^2) := by
  apply (H.bounded_sum (mutualSignal x b) d H.dpos H.signal_center H.signal_abs
    H.signal_variance).mono
  intro ω hω
  rw [← signal_sum]
  exact hω.trans H.linear_threshold

lemma linear_event (fit : Bool) :
    Likely μ (cost n) (fun ω =>
      |⟪mutualVector x b, quadraticFit x b fit ω.1⟫| ≤ d^2 * (radius n d)^2) :=
  (H.projection fit (mutualVector x b) H.dpos H.signal_norm).mono
    fun _ h => h.trans H.linear_threshold

end Setting

end Concentration
end Dense
end ReceiverTest
