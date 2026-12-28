module

public import LiftEdges.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LiftEdges

/-- Compare the exterior spectral parameter with the row bound. See `lem:margin`. -/
theorem margin (t k : ℝ) (ht : 0 < t) (hu : t < 1) (hk : k ≤ 2) :
    0 < (1-t)^2 ∧ (1-t)^2 ≤ 2 - (1 + (1-k)*t^2) - k*t := by
  refine ⟨pow_pos (sub_pos.mpr hu) _, ?_⟩
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) ht.le) (sub_nonneg.mpr hu.le)]

/-- Resolve a perturbation supported on the columns of U. See `lem:update`. -/
theorem update {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A G : Matrix V V ℂ) (U : Matrix V I ℂ) (B : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hg : A * G = 1) (hc : (1 + B * G * U) * C = 1) :
    (A + U * B) * (G - G * U * C * B * G) = 1 := by
  have h : (A + U * B) * G * U = U * (1 + B * G * U) := by
    rw [Matrix.add_mul, hg, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h' : (A + U * B) * (G * U * C * B * G) = U * B * G := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h, Matrix.mul_assoc U (1 + B * G * U), hc, Matrix.mul_one]
  rw [Matrix.mul_sub, h', Matrix.add_mul, hg, add_sub_cancel_right]

/-- Bound a single weight of a spectral measure by its Poisson integral. See `lem:projector`. -/
theorem projector {I : Type} [Fintype I] (a u : I → ℝ) (j : I)
    (h M : ℝ) (hh : 0 < h)
    (hm : ∑ i, u i ^ 2 * h / ((a i - a j)^2 + h^2) ≤ M) :
    u j ^ 2 ≤ M*h := by
  let f (i : I) := u i ^ 2 * h / ((a i - a j)^2 + h^2)
  have h0 : f j ≤ M := (single_le_sum (f := f)
    (fun i _ => by unfold f; positivity) (mem_univ j)).trans hm
  have h1 : f j = u j ^ 2 / h := by
    unfold f
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    field_simp
  exact (div_le_iff₀ hh).mp (h1 ▸ h0)

end LiftEdges
