module

public import MarkedLaw.Renewal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedLaw



/-- The index recurrence eliminates multiplication by the squared parameter. See `lem:contour`. -/
theorem contour (t y : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) :
    (A (y-2) - t^2 * A y)/2 =
    (y-1/2)*A (y+1) - y*(y+2)/2 * A (y+4) := by
  have h₁ := ha (y+1)
  have h₂ := ha (y+2)
  have h₄ := ha (y+4)
  rw [show y+1-2 = y-1 by ring, show y+1-3 = y-2 by ring] at h₁
  rw [show y+2-2 = y by ring, show y+2-3 = y-1 by ring] at h₂
  rw [show y+4-2 = y+2 by ring, show y+4-3 = y+1 by ring] at h₄
  linarith [congrArg (fun k => t*k) h₂, congrArg (fun k => y*k) h₄]

/-- The derivative of a profile sum is an adjacent flux difference. See `lem:balance`. -/
theorem balance (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (r : ℕ) :
    coefficient r * ((A (index r-2) - t^2*A (index r))/2) =
      flux r A - flux (r+1) A := by
  rw [contour t _ A ha]
  unfold flux index
  rw [Nat.cast_add, Nat.cast_one,
    show 3*((r:ℝ)+1)+1/2+1 = 3*(r:ℝ)+1/2+4 by ring]
  have h := congrArg (fun k => k * A (3*(r:ℝ)+1/2+4)) (step r)
  linarith

/-- The derivative of the partial normalization sum is a boundary term. See `thm:total`. -/
theorem telescope (t : ℝ) (A : ℝ → ℝ)
    (ha : ∀ v, (v-2) * A v = t*A (v-2) + A (v-3)) (n : ℕ) :
    (∑ r ∈ range n, coefficient r * ((A (index r-2) - t^2*A (index r))/2)) =
      -flux n A := by
  induction n with
  | zero => simp [flux]
  | succ n ih =>
    rw [sum_range_succ, ih, balance t A ha]
    ring

/-- A product over half integers reduces to an ordinary factorial. See `lem:half`. -/
theorem half (m : ℕ) :
    (m.factorial : ℝ) * (∏ i ∈ range m, ((i:ℝ)+1/2)) =
      ((2*m).factorial : ℝ)/4^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, Nat.factorial_succ, show 2*(m+1) = 2*m+1+1 by ring,
      Nat.factorial_succ, Nat.factorial_succ (2*m)]
    push_cast
    calc
      _ = ((m:ℝ)+1) * ((m:ℝ)+1/2) *
          ((m.factorial : ℝ) * ∏ i ∈ range m, ((i:ℝ)+1/2)) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- The profile containing only double marks has the required coefficient. See `thm:bicyclic`. -/
theorem bicyclic (m : ℕ) :
    Real.sqrt (2/3) * ((5:ℝ)/24)^m /
      (3^m * ((m.factorial : ℝ) * ∏ i ∈ range m, ((i:ℝ)+1/2))) =
      target m := by
  rw [half]
  unfold target
  rw [show (5:ℝ)/18=5/24*4/3 by norm_num, div_pow (5/24*4:ℝ), mul_pow (5/24:ℝ)]
  field_simp

end MarkedLaw
