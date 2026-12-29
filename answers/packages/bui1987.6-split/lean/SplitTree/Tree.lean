module

public import SplitTree.Parts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SplitTree



/-- A sign sum selects allocations of even total degree at every leaf. See `lem:filter`. -/
theorem evenFilter {V : Type} (I : Finset V) (t : V → ℕ) :
    (∑ S ∈ I.powerset, ∏ i ∈ S, parity (t i)) =
      if ∀ i ∈ I, Even (t i) then (2:ℤ)^I.card else 0 := by
  rw [← Finset.prod_one_add (f := fun i => parity (t i))]
  split
  · rename_i h
    have he (i : V) (hi : i ∈ I) : 1 + parity (t i) = 2 := by
      unfold parity
      rw [(h i hi).neg_one_pow]
      norm_num
    rw [prod_congr rfl he, prod_const]
  · rename_i h
    push Not at h
    obtain ⟨i, hi, ho⟩ := h
    apply prod_eq_zero hi
    unfold parity
    rw [ho.neg_one_pow]
    norm_num

/-- Squared demands are minimized by equal allocation. See `lem:cost`. -/
theorem squareCost {V : Type} (I : Finset V) (x : V → ℝ)
    (t D : ℝ) (h : (∑ i ∈ I, x i) = I.card*t - 2*D) :
    I.card*t^2 - 4*t*D ≤ ∑ i ∈ I, (x i)^2 := by
  have he := sum_nonneg (s := I) (fun i _ => sq_nonneg (x i - t))
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, h] at he
  linarith

/-- A factor of two between predicted counts separates neighboring levels. See `lem:sibling`. -/
theorem sibling (u v x y : ℝ) (hu : 0 < u)
    (hx : 99*u ≤ 100*x) (hy : 100*y ≤ 101*v) (hv : 2*v ≤ u) :
    y < x := by
  linarith

/-- The rounded block boundary beats incident demand up through three fifths. See `lem:block`. -/
theorem block (u v x c t : ℝ)
    (hu : 0 < u) (hv : 2*v ≤ 3*u)
    (hx : 0 < x) (hx' : 5*x ≤ 3)
    (hc : 99*4*u*x*(1-x) ≤ 100*c) (ht : 100*t ≤ 101*v*x) :
    t < c := by
  have h₁ := mul_le_mul_of_nonneg_right hv hx.le
  have h₂ := mul_le_mul_of_nonneg_left hx' (mul_pos hu hx).le
  linarith [mul_pos hu hx]

/-- Positive leaf savings propagate a nonnegative block margin. See `lem:lift`. -/
theorem liftMargin (c t c' t' m z : ℤ)
    (h : c' - t' ≥ c - t + z - m) (hz : m < z)
    (hct : t ≤ c) : t' < c' := by
  linarith

end SplitTree
