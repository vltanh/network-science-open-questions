module

public import SwapEnergy.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

private theorem undo (w i : V) (x : Config V) : turn w i (turn w i x) = x := by
  funext t
  simp [turn]

private theorem same (w i : V) (x : Config V) (h : x w = x i) : turn w i x = x := by
  funext t
  simp only [turn, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with hw hi
  · exact h.symm.trans (congrArg x hw.symm)
  · exact h.trans (congrArg x hi.symm)
  · rfl

private theorem braid (w i j : V) (_hw : w ≠ i) (hj : w ≠ j) (h : i ≠ j)
    (x : Config V) : turn w j (turn w i x) = turn w i (turn i j x) := by
  funext t
  simp only [turn, Function.comp_apply, Equiv.swap_apply_def]
  grind

private theorem alternating (f : Config V → ℝ) (w i j : V) (h : i ≠ j) (x : Config V) :
    diff (diff f w j) w i x + diff (diff f w i) w j x =
    diff f w i x + diff f w j x - diff f i j x := by
  by_cases hw : w = i
  · subst w
    simp [diff, turn]
  by_cases hj : w = j
  · subst w
    simp [diff, turn, Equiv.swap_comm j i]
  have a := braid w i j hw hj h x
  have b := braid w j i hj hw h.symm x
  have e : turn j i = turn i j := by unfold turn; rw [Equiv.swap_comm j i]
  rw [e] at b
  unfold diff
  by_cases h₁ : x w = x i
  · have r : turn w i (turn w j x) = turn i j x := by
      rw [b]
      apply same
      simp [turn, Equiv.swap_apply_of_ne_of_ne hw hj, h₁]
    rw [r, same w i x h₁]
    ring
  by_cases h₂ : x w = x j
  · have r : turn w j (turn w i x) = turn i j x := by
      rw [a]
      apply same
      simp [turn, Equiv.swap_apply_of_ne_of_ne hw hj, h₂]
    rw [r, same w j x h₂]
    ring
  have eq := (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ h₁ h₂
  rw [a, b, same i j x eq]
  ring

variable [Fintype V]

private theorem adjoint (f g : Config V → ℝ) (w i : V) :
    (∑ x, diff f w i x * g x) = ∑ x, f x * diff g w i x := by
  let p : Equiv.Perm (Config V) := ⟨turn w i, turn w i, undo w i, undo w i⟩
  have e := Equiv.sum_comp p (fun x => f x * g (turn w i x))
  change (∑ x, f (turn w i x) * g (turn w i (turn w i x))) = _ at e
  simp_rw [undo] at e
  simp only [diff, sub_mul, mul_sub, sum_sub_distrib, e]

/-- The binary exchange gradients determine a star Gram matrix. See `lem:correlation`. -/
theorem correlation {V : Type} [Fintype V] (f : Config V → ℝ) (w i j : V) :
    2 * (∑ x, diff f w i x * diff f w j x) =
      energy f w i + energy f w j - energy f i j +
        (if i = j then 2 * energy f w i else 0) := by
  by_cases h : i = j
  · subst j
    have ez : energy f i i = 0 := by simp [energy, diff, turn]
    have e : (∑ x, diff f w i x * diff f w i x) = 2 * energy f w i := by
      rw [adjoint, energy, mul_sum]
      apply sum_congr rfl
      intro x _
      unfold diff
      rw [undo]
      ring
    rw [e, ez, ite_eq_left rfl]
    ring
  rw [ite_eq_right h, add_zero]
  have e : (∑ x, diff f w i x * diff f w j x) = ∑ x, diff f w j x * diff f w i x :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [two_mul]
  conv => lhs; rhs; rw [e]
  rw [adjoint, adjoint, ← sum_add_distrib]
  simp only [energy, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_add, alternating f w i j h]
  ring

theorem energy_nn (f : Config V → ℝ) (i j : V) : 0 ≤ energy f i j := by
  have e := correlation f i j j
  have ez : energy f j j = 0 := by simp [energy, diff, turn]
  have h : 0 ≤ ∑ x, diff f i j x * diff f i j x :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [ite_eq_left rfl, ez] at e
  linarith

theorem energy_sym (f : Config V → ℝ) (i j : V) : energy f i j = energy f j i := by
  unfold energy diff turn
  rw [Equiv.swap_comm i j]

end SwapEnergy
