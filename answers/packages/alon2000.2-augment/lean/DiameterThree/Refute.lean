module

public import DiameterThree.Cube

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

/-- No quadratic saving bound holds even if the threshold depends on the degree. See `thm:refute`. -/
theorem refutation (C d₀ : ℕ) :
    ∃ D ≥ d₀, ∀ N : ℕ, ∃ n ≥ N, ∃ b, Witness n D b ∧ b+C*D^2 < n := by
  let q := 9*C + d₀ + 2
  have hq : 0 < q := by unfold q; omega
  refine ⟨3*q, by unfold q; omega, fun N =>
    ⟨q^3+N+1, by omega, q^2+N, cube q N hq, ?_⟩⟩
  have h := Nat.mul_le_mul_right (q^2) (show 9*C+1 ≤ q by unfold q; omega)
  linarith

end DiameterThree
