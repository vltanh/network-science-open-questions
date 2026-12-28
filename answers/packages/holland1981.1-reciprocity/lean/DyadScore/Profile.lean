module

public import DyadScore.Bias

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- A quadratic sandwich at the maximizing and comparison points. See `lem:squeeze`. -/
theorem squeeze (g : ℝ → ℝ) (u a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hm : g (u/b) ≤ g t)
    (hl : 2*u*(u/b) - b*(u/b)^2 ≤ 2*(g (u/b) - g 0))
    (hr : 2*(g t - g 0) ≤ 2*u*t - a*t^2) :
    u^2/b ≤ 2*(g t - g 0) ∧ 2*(g t - g 0) ≤ u^2/a := by
  constructor
  · have h : 2*u*(u/b) - b*(u/b)^2 = u^2/b := by
      field_simp
      ring
    linarith
  · apply le_trans hr
    rw [le_div_iff₀ ha]
    nlinarith only [sq_nonneg (a*t-u)]

private theorem bandBound (μ X Y : V → ℝ) (d r : ℝ) (hp : ∀ i, 0 ≤ μ i) :
    band μ Y r ≤ band μ X (r+d) + ∑ i, if d < |Y i - X i| then μ i else 0 := by
  unfold band
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := hp i
  split_ifs with hy hx he he hx he he <;> try linarith
  exact False.elim (by linarith [neg_le_abs (Y i - X i)])

/-- Transfer of a radius distribution through an exceptional event. See `thm:transfer`. -/
theorem transfer {V : Type} [Fintype V] (μ Y X : V → ℝ) (F : ℝ → ℝ)
    (d ε η r : ℝ) (hp : ∀ i, 0 ≤ μ i)
    (hb : (∑ i, if d < |Y i - X i| then μ i else 0) ≤ ε)
    (hF : ∀ t, |band μ X t - F t| ≤ η)
    (hl : ∀ a b, F a - F b ≤ |a-b|) :
    |band μ Y r - F r| ≤ |d| + ε + η := by
  have one := bandBound μ X Y d r hp
  have two := bandBound μ Y X d (r-d) hp
  simp only [sub_add_cancel, abs_sub_comm (X _) (Y _)] at two
  have hi := hl (r+d) r
  have lo := hl r (r-d)
  rw [show r+d-r = d by ring] at hi
  rw [show r-(r-d) = d by ring] at lo
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hF (r-d))).1]
  · linarith [(abs_le.mp (hF (r+d))).2]

end DyadScore
