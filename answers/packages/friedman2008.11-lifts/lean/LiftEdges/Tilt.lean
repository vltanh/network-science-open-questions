module

public import LiftEdges.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LiftEdges

/-- Expand the mean squared error in moments of the likelihood. See `lem:residual`. -/
theorem residual {V : Type} [Fintype V] (p L g : V → ℝ) :
    error p L g = test p L L - 2*test p L g + test p g g := by
  unfold error test
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Bound a tilted observable using an approximation to the likelihood. See `thm:tilt`. -/
theorem tilt {V : Type} [Fintype V] (p L g z : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hz : ∀ i, |z i| ≤ 1) (b : ℝ) :
    |test p L z - b| ≤ Real.sqrt (error p L g) + |test p g z - b| := by
  let f (i : V) := Real.sqrt (p i) * (L i - g i)
  let u (i : V) := Real.sqrt (p i) * z i
  have h0 : (∑ i, u i ^ 2) ≤ 1 := by
    refine le_trans ?_ hn.le
    refine sum_le_sum fun i _ => ?_
    unfold u
    rw [mul_pow, Real.sq_sqrt (hp i)]
    exact mul_le_of_le_one_right (hp i) (by
      nlinarith only [(abs_le.mp (hz i)).1, (abs_le.mp (hz i)).2])
  have h1 : (∑ i, f i ^ 2) = error p L g := by
    unfold error f
    exact sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp i)]
  have h2 : test p L z - test p g z = ∑ i, f i * u i := by
    unfold test f u
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i)]
    ring
  have h3 : (test p L z - test p g z)^2 ≤ error p L g := by
    rw [h2, ← h1]
    apply (sum_mul_sq_le_sq_mul_sq univ f u).trans
    exact mul_le_of_le_one_right (sum_nonneg fun i _ => sq_nonneg _) h0
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq_eq_abs] at h4
  exact (abs_sub_le _ (test p g z) _).trans (add_le_add_left h4 _)

private theorem push {V W : Type} [Fintype V] [Fintype W] (p z : V → ℝ)
    (r : W → ℝ) (s : W → V)
    (hs : ∀ i, ∑ j, (if s j = i then r j else 0) = p i) :
    ∑ i, p i * z i = ∑ j, r j * z (s j) := by
  simp only [← hs, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [ite_mul]

/-- Compare an observable before and after planting a pattern by a coupling. See `thm:planting`. -/
theorem planting {V W : Type} [Fintype V] [Fintype W] (p L z : V → ℝ)
    (r : W → ℝ) (s t : W → V)
    (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, ∑ j, (if s j = i then r j else 0) = p i)
    (ht : ∀ i, ∑ j, (if t j = i then r j else 0) = p i * L i) :
    |test p L z - ∑ i, p i * z i| ≤ ∑ j, r j * |z (t j) - z (s j)| := by
  unfold test
  rw [push _ z r t ht, push _ z r s hs, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hr i)]

end LiftEdges
