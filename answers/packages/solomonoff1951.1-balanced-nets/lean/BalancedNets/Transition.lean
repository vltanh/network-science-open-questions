module

public import BalancedNets.Layers
public import BalancedNets.Occupancy
import Mathlib.Tactic.Ring

/-! Conditional law of the next frontier. Exposing a history leaves its frontier rows
independent and unobserved. -/

public section

namespace BalancedNets

open Finset

variable {V : Type*} [DecidableEq V]

private def mix (F : Finset V) (g h : Net V) : Net V := fun x => if x ∈ F then h x else g x

private lemma mix_mix (F : Finset V) (g h : Net V) :
    mix F (mix F g h) (mix F h g) = g := by
  funext x
  by_cases hx : x ∈ F <;> simp [mix, hx]

private def switchRows (F : Finset V) : Equiv.Perm (Net V × Net V) where
  toFun w := (mix F w.1 w.2, mix F w.2 w.1)
  invFun w := (mix F w.1 w.2, mix F w.2 w.1)
  left_inv w := by simp [mix_mix]
  right_inv w := by simp [mix_mix]

variable [Fintype V] (p : Draw V) (d : V → ℕ)

private lemma mass_mix (F : Finset V) (g h : Net V) :
    mass p d (mix F g h) * mass p d (mix F h g) = mass p d g * mass p d h := by
  unfold mass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ F <;> simp [mix, hx, mul_comm]

private lemma independent (F : Finset V) (X Y : Net V → ℝ)
    (hx : ∀ g h, X (mix F g h) = X g) (hy : ∀ g h, Y (mix F h g) = Y g) :
    (∑ g, mass p d g * (X g * Y g)) =
      (∑ g, mass p d g * X g) * ∑ h, mass p d h * Y h := by
  calc
    _ = (∑ g, mass p d g * (X g * Y g)) * ∑ h, mass p d h := by rw [mass_sum, mul_one]
    _ = _ := by
      rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (switchRows F)
      rintro ⟨g, h⟩
      change mass p d g * (X g * Y g) * mass p d h =
        mass p d (mix F g h) * X (mix F g h) * (mass p d (mix F h g) * Y (mix F h g))
      rw [hx, hy, mul_mul_mul_comm (mass p d (mix F g h)), mass_mix]
      ring

/-- Exact next-layer probability times the probability of the observed history.
The product identity also applies when the specified history has probability zero. -/
theorem frontier_law (S : Finset V) (R : ℕ → Finset V) (n : ℕ) (J : Finset V) :
    (∑ g, mass p d g * bit (Observed g S R n ∧ reached g S (n + 1) \ reached g S n = J)) =
      (∑ g, mass p d g * bit (Observed g S R n)) *
        ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          cap p (R n ∪ (J \ K)) ^ (∑ x ∈ frontier R n, d x) := by
  let F := frontier R n
  let X := fun g => bit (Observed g S R n)
  let Y := fun g => bit (F.biUnion g \ R n = J)
  have hx (g h : Net V) : X (mix F g h) = X g := by
    apply congrArg bit
    apply propext
    constructor
    · exact fun ho => ho.change fun x hx => by simp [mix, F, hx]
    · exact fun ho => ho.change fun x hx => by simp [mix, F, hx]
  have hy (g h : Net V) : Y (mix F h g) = Y g := by
    have he : F.biUnion (mix F h g) = F.biUnion g :=
      biUnion_congr rfl fun x hx => by simp [mix, hx]
    simp only [Y, he]
  rw [← occupancy p d (frontier R n) (R n) J, ← independent p d F X Y hx hy]
  apply sum_congr rfl
  intro g _
  by_cases ho : Observed g S R n
  · rw [ho.next, bit_and]
  · simp [X, ho]

end BalancedNets
