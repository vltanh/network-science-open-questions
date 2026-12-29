module

public import TreeContour.Estimates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeContour



/-- The first coefficient in the multigraph log ratio is quadratic. See `lem:linear`. -/
theorem linearTerm (c k : ℝ) :
    (2-c/2)*k^2 - (1+2/c)*(k*(k-1)/2) = alpha c*k^2 + beta c false*k := by
  simp only [alpha, beta, Bool.false_eq_true, ite_false]
  ring

/-- Simplicity shifts the linear coefficient. See `lem:simplicity`. -/
theorem simplicity (c k : ℝ) :
    beta c false*k + (-1/2-c/2)*(c-2)*k = beta c true*k := by
  simp only [beta, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The curvature and linear term do not vanish together. See `lem:nonzero`. -/
theorem nonzero (c : ℝ) (simple : Bool) (hc : 1 < c) :
    alpha c ≠ 0 ∨ beta c simple ≠ 0 := by
  by_cases h : alpha c = 0
  · right
    have hc' : 0 < c := by linarith
    unfold alpha at h
    field_simp at h
    have h' : (c-1)*(c-2) = 0 := by nlinarith
    have he : c = 2 := by rcases mul_eq_zero.mp h' with h'|h' <;> linarith
    cases simple <;> norm_num [he, beta]
  exact Or.inl h

/-- The signed correction is nonzero on any support containing three distinct values. See `lem:support`. -/
theorem support (c : ℝ) (simple : Bool) (a b y u v : ℝ) (hc : 1 < c)
    (hu : y ≠ u) (hv : y ≠ v) (huv : u ≠ v) :
    correction c simple a b y ≠ 0 ∨ correction c simple a b u ≠ 0 ∨
      correction c simple a b v ≠ 0 := by
  by_contra! h
  obtain ⟨hy, hu', hv'⟩ := h
  have diff (t : ℝ) (ht : y ≠ t) (h' : correction c simple a b t = 0) :
      alpha c * (y+t-2*a) + beta c simple = 0 := by
    apply (mul_eq_zero.mp (show (y-t)*(alpha c * (y+t-2*a) + beta c simple) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ht)
    rw [show (y-t)*(alpha c * (y+t-2*a) + beta c simple) =
      correction c simple a b y - correction c simple a b t by unfold correction; ring, hy, h', sub_zero]
  have h₁ := diff u hu hu'
  have h₂ := diff v hv hv'
  have ha : alpha c = 0 := (mul_eq_zero.mp (show alpha c * (u-v) = 0 by
    linarith)).resolve_right (sub_ne_zero.mpr huv)
  rcases nonzero c simple hc with h'|h'
  · exact h' ha
  apply h'
  simpa [ha] using h₁

end TreeContour
