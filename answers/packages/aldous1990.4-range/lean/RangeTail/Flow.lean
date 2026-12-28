module

public import RangeTail.Tail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

/-- A large forward probability forces a flow discrepancy unless the observed mass is small. See `lem:charge`. -/
theorem mass_charge (ρ b a d x y z : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (ha : ρ ≤ a) (hd : 0 ≤ d) (hu : d * ρ ≤ 1) (hx : b < x)
    (hy : 0 ≤ y) (hxy : x * y ≤ (ρ * b / 2)^2) :
    z ≤ 3 * |z - a * x| + 2 * |z - d * y| := by
  have hx0 := hb.trans hx
  have h1 : 4 * y ≤ ρ * (ρ * b) := by
    apply le_of_mul_le_mul_left _ hb
    nlinarith [mul_le_mul_of_nonneg_right hx.le hy]
  have h2 : 4 * (d*y) ≤ a*x := by
    calc
      _ = d * (4*y) := by ring
      _ ≤ d * (ρ * (ρ*b)) := mul_le_mul_of_nonneg_left h1 hd
      _ = (d*ρ) * (ρ*b) := by ring
      _ ≤ ρ*b := mul_le_of_le_one_left (by positivity) hu
      _ ≤ a*x := mul_le_mul ha hx.le hb.le (hr.le.trans ha)
  linarith [neg_le_abs (z - a*x), le_abs_self (z - d*y),
    abs_nonneg (z - a*x), mul_nonneg hd hy]

/-- A common scale follows by summing the column budgets. See `lem:scale`. -/
theorem choose_scale {I V : Type} [Fintype I] [Fintype V] (D : I → V → ℝ)
    (w : I → ℝ) (B r : ℝ) (hd : ∀ i v, 0 ≤ D i v)
    (hB : ∀ v, ∑ i, D i v ≤ B) (hw : ∀ i, 0 < w i)
    (hr : (Fintype.card V : ℝ) * B < r * ∑ i, w i) :
    ∃ i, ((univ.filter fun v => w i < D i v).card : ℝ) ≤ r := by
  by_contra! h
  have h1 (i : I) : r * w i ≤ ∑ v, D i v := by
    refine (mul_le_mul_of_nonneg_right (h i).le (hw i).le).trans ?_
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro v _
    split
    · exact le_of_lt (by assumption)
    · exact hd i v
  apply not_le_of_gt hr
  rw [mul_sum]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun v _ => hB v)

end RangeTail
