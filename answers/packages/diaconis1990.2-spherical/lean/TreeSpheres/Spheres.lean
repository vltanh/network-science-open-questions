module

public import TreeSpheres.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeSpheres



/-- Reflection at the final level gives the spherical boundary polynomial. See `thm:leaf`. -/
theorem leaf (p q x : ℝ) (hp : p ≠ 0) (hs : p+q = 1) (n : ℕ) :
    defect p q x (n+1) = (x^2-1) * B p q x n := by
  have hh : q = 1-p := by linarith
  subst q
  induction n using Nat.twoStepInduction with
  | zero => simp [defect, sphere, B, pol]; ring
  | one =>
    simp [defect, sphere, B, pol]
    field_simp
    ring
  | more n h k =>
    have hr : defect p (1-p) x (n+2+1) =
        (x*defect p (1-p) x (n+1+1) - (1-p)*defect p (1-p) x (n+1))/p := by
      simp only [defect, sphere, Nat.add_sub_cancel]
      rw [pol, pol]
      ring
    rw [hr, h, k]
    unfold B
    rw [pol]
    ring

/-- The auxiliary recurrence restricted to a cosine argument. See `lem:sine`. -/
theorem sine (p q t θ : ℝ) (hp : p ≠ 0) (hq : q = p*t^2) (n : ℕ) :
    B p q (2*p*t*Real.cos θ) n * Real.sin θ =
    t^n * Real.sin (((n:ℝ)+1)*θ) := by
  subst q
  induction n using Nat.twoStepInduction with
  | zero => simp [B, pol]
  | one =>
    simp only [B, pol, Nat.cast_one, pow_one]
    rw [show (1+1:ℝ)*θ = θ+θ by ring, Real.sin_add]
    field_simp
    ring
  | more n h k =>
    have eid : Real.sin (((n:ℝ)+2+1)*θ) =
        2*Real.cos θ*Real.sin (((n:ℝ)+1+1)*θ) - Real.sin (((n:ℝ)+1)*θ) := by
      rw [show ((n:ℝ)+2+1)*θ = ((n:ℝ)+1+1)*θ + θ by ring,
        show ((n:ℝ)+1)*θ = ((n:ℝ)+1+1)*θ - θ by ring,
        Real.sin_add, Real.sin_sub]
      ring
    unfold B at *
    push_cast at k ⊢
    rw [eid, pol]
    field_simp at h k ⊢
    linear_combination 2*t*Real.cos θ*k - t^2*h

/-- Zeros of the leaf defect on the cosine parametrization. See `thm:roots`. -/
theorem roots (p q t θ : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (hq : q = p*t^2) (ht : t ≠ 0) (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    defect p q (2*p*t*Real.cos θ) (n+1) = 0 ↔
      (2*p*t*Real.cos θ)^2 = 1 ∨ Real.sin (((n:ℝ)+1)*θ) = 0 := by
  rw [leaf p q _ hp hs, mul_eq_zero, sub_eq_zero]
  have he := sine p q t θ hp hq n
  have hv := congrArg (fun u => u = 0) he
  simp only [mul_eq_zero, hθ, pow_ne_zero n ht, or_false, false_or] at hv
  rw [hv]

end TreeSpheres
