module

public import ReceiverTest.Sparse

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {V : Type} [Fintype V]

/-- Variance after projecting the deviance on the count. See `lem:projected`. -/
theorem projected (s c d a : ℝ) (hd : 0 < d) :
    s - c^2/d ≤ s - 2*a*c + a^2*d ∧
    s - 2*(c/d)*c + (c/d)^2*d = s - c^2/d := by
  constructor
  · have h := div_nonneg (sq_nonneg (c-a*d)) hd.le
    calc
      _ ≤ s-c^2/d + (c-a*d)^2/d := le_add_of_nonneg_right h
      _ = _ := by field_simp; ring
  · field_simp
    ring

/-- Sign of the centered integral kernel. See `lem:kernel`. -/
theorem kernel (t : ℝ) (ht : 0 < t)
    (h : t < 1 → 2*t/(2-t) < -Real.log (1-t)) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by
  unfold crossing
  split_ifs with h1
  · have hh := (div_lt_iff₀ (show 0 < 2-t by linarith)).mp (h h1)
    have h2 : 0 < -Real.log (1-t) := lt_trans (by
      exact div_pos (by positivity) (by linarith)) (h h1)
    generalize -Real.log (1-t) = u at hh h2 ⊢
    constructor
    · intro
      field_simp
      linarith
    · intro
      linarith
  · constructor <;> intro <;> field_simp <;> linarith

/-- The Poisson mean lies on opposite sides of one at the test endpoints. See `lem:ends`. -/
theorem endpoints (u v : ℝ)
    (hu : u ≤ 2*(9/20)*(799/1000 + 9/20*(6932/10000)))
    (hv : 693/1000 + 606/1000*((1/2+1/24)*(693/1000)+109/800) ≤ v) :
    u < 1 ∧ 1 < v := by
  constructor <;> linarith

/-- Factorial bound on large counts. See `lem:tangent`. -/
theorem tangent (d y : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hy : 2 ≤ y) (hl : Real.log (2/d) ≤ 3/2) :
    D d y - 1 ≤ y*(y-1) := by
  have hy' : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < y/2 by positivity)
  rw [Real.log_div hy'.ne' (by norm_num)] at h
  rw [Real.log_div (by norm_num) hd.ne'] at hl
  unfold D
  rw [Real.log_div hy'.ne' hd.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h hy'.le,
    mul_le_mul_of_nonneg_left hl hy'.le, hd']

/-- Squared factorial moment in the falling factorial basis. See `lem:deviation`. -/
theorem deviation (y : ℝ) :
    (y*(y-1))^2 =
      y*(y-1)*(y-2)*(y-3)+4*y*(y-1)*(y-2)+2*y*(y-1) := by
  ring

/-- Uniform exclusion of the chi-square variance at a tuned mean. See `lem:mismatch`. -/
theorem mismatch (d v : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hv : v ≤ 4/9+d^4+4*d^3+2*d^2) :
    v < 2 := by
  apply lt_of_le_of_lt hv
  calc
    _ ≤ (4:ℝ)/9+(1/2)^4+4*(1/2)^3+2*(1/2)^2 := by gcongr
    _ < _ := by norm_num

private theorem massBound (μ X Y : V → ℝ) (d r : ℝ) (hp : ∀ i, 0 ≤ μ i) :
    mass μ Y r ≤ mass μ X (r+d) + ∑ i, if d < |Y i - X i| then μ i else 0 := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := hp i
  split_ifs with hy hx he he hx he he <;> try linarith
  exact False.elim (by linarith [neg_le_abs (Y i - X i)])

/-- Transfer of a distribution function through an exceptional event. See `thm:transfer`. -/
theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |mass μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |mass μ Y r - F r| ≤ |d| + ε + η := by
  have one := massBound μ X Y d r hp
  have two := massBound μ Y X d (r-d) hp
  simp only [sub_add_cancel, abs_sub_comm (X _) (Y _)] at two
  have hi := hl (r+d) r
  have lo := hl r (r-d)
  rw [show r+d-r = d by ring] at hi
  rw [show r-(r-d) = d by ring] at lo
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hF (r-d))).1]
  · linarith [(abs_le.mp (hF (r+d))).2]

end ReceiverTest
