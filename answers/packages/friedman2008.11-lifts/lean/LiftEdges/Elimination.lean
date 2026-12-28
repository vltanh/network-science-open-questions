module

public import LiftEdges.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LiftEdges

/-- Complete the square with the response to the center values. See `lem:square`. -/
theorem square {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (x : V → ℝ) (y : W → ℝ) :
    block A B D x y =
      pair A x x - pair B x (T x) + pair D (y - T x) (y - T x) := by
  have h : pair D (y - T x) (y - T x) =
      pair D y y - pair D (T x) y - (pair D y (T x) - pair D (T x) (T x)) := by
    simp only [pair, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
  unfold block
  rw [h, hd y (T x), ht x y, ht x (T x)]
  ring

/-- Test positivity on the center by eliminating the interior. See `thm:elimination`. -/
theorem elimination {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (hn : ∀ y, 0 ≤ pair D y y) :
    (∀ x y, 0 ≤ block A B D x y) ↔ (∀ x, pair B x (T x) ≤ pair A x x) := by
  constructor
  · intro h x
    have h0 := h x (T x)
    rw [square A B D T hd ht, sub_self] at h0
    have h1 : pair D 0 0 = 0 := by simp [pair]
    rw [h1, add_zero] at h0
    exact sub_nonneg.mp h0
  · intro h x y
    rw [square A B D T hd ht]
    exact add_nonneg (sub_nonneg.mpr (h x)) (hn _)

/-- Test a linear bound at the supremum of a family of quotients. See `lem:threshold`. -/
theorem threshold (a b : ℝ) (hb : 0 < b) (C : Set ℝ) (r : ℝ)
    (hr : IsLUB C r) : (∀ x ∈ C, 0 ≤ a - b*x) ↔ b*r ≤ a := by
  constructor
  · intro h
    rw [mul_comm, ← le_div_iff₀ hb]
    apply hr.2
    intro x hx
    rw [le_div_iff₀ hb, mul_comm]
    exact sub_nonneg.mp (h x hx)
  · intro h x hx
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hr.1 hx) hb.le).trans h)

end LiftEdges
