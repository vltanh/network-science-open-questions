module

public import LocalStop.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LocalStop

variable {V : Type}

/-- Contraction of signed measures of mass zero. See `lem:contract`. -/
theorem contract (V : Type) [Fintype V] (P : V → V → ℝ) (π u : V → ℝ)
    (hc : ∀ x, ∑ y, |P x y - π y| ≤ 1/2) (hu : ∑ x, u x = 0) :
    ∑ y, |∑ x, u x * P x y| ≤ (∑ x, |u x|)/2 := by
  calc
    _ = ∑ y, |∑ x, u x * (P x y - π y)| := by
      apply sum_congr rfl
      intro y _
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu, zero_mul, sub_zero]
    _ ≤ ∑ y, ∑ x, |u x| * |P x y - π y| := by
      apply sum_le_sum
      intro y _
      simp only [← abs_mul]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x, |u x| * ∑ y, |P x y - π y| := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ x, |u x| * (1/2) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- The rare coin stays away from its boundary and supplies the missing endpoint mass. See `lem:accept`. -/
theorem accept (p q δ : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hl : (1-δ/8)*p ≤ q) (hu : q ≤ (1+δ/8)*p) :
    1/4 ≤ rare p q δ ∧ rare p q δ ≤ 3/4 ∧
    q*((1-δ)+δ*rare p q δ) = (1-δ/2)*p := by
  unfold rare
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hd, le_sub_iff_add_le, le_div_iff₀ hq]
    have a : 0 ≤ 1/4*δ + (1-δ) := by linarith
    have z := mul_le_mul_of_nonneg_left hu a
    nlinarith [show 0 ≤ δ^2*p by positivity]
  · rw [div_le_iff₀ hd, sub_le_iff_le_add, div_le_iff₀ hq]
    have a : 0 ≤ 3/4*δ + (1-δ) := by linarith
    have z := mul_le_mul_of_nonneg_left hl a
    nlinarith [show 0 ≤ δ^2*p by positivity]
  · field_simp
    ring

/-- The accepted mass through finitely many attempts does not depend on the current state. See `lem:renewal`. -/
theorem renewal (V : Type) [Fintype V] (R : V → V → ℝ) (F : ℕ → V → ℝ) (p a : ℝ)
    (hr : ∀ x, ∑ y, R x y = 1-a) (hz : ∀ x, F 0 x = 0)
    (hs : ∀ n x, F (n+1) x = a*p + ∑ y, R x y * F n y) (n : ℕ) (x : V) :
    F n x = (1-(1-a)^n)*p := by
  induction n generalizing x with
  | zero => simp [hz]
  | succ n ih =>
    simp only [hs, ih, ← sum_mul, hr, pow_succ]
    ring

end LocalStop
