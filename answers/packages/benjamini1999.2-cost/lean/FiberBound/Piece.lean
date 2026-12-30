module

public import FiberBound.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {V : Type}

/-- Lemma 14 `lem:piece`.
Local edge charges are bounded by the piece budget and are strict at zero input. -/
theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) ≤ k := by positivity
  unfold load budget
  rcases h with ⟨hm, hm', hc, hx, hf, ht⟩ | ⟨rfl, hc', hx, hf⟩ | ⟨rfl, rfl, rfl, hf⟩
  · have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hf₀ : (f:ℝ) ≤ 1 := by exact_mod_cast hf
    have hx₀ : (x:ℝ) ≤ k := by exact_mod_cast hx
    have hfm := mul_le_mul_of_nonneg_left hf₀ hu
    simp only [show m ≠ k+1 by omega, ite_false]
    constructor
    · by_cases he : c = m
      · simp only [ht he, he, Nat.cast_zero, mul_zero]
        split
        · rename_i h
          simp [h]
        · rename_i h
          have h₀ : (x:ℝ)+1 ≤ k := by exact_mod_cast (show x+1 ≤ k by omega)
          nlinarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) m)]
      · have hc' : (c:ℝ)+1 ≤ m := by exact_mod_cast (show c+1 ≤ m by omega)
        have he₁ := mul_le_mul_of_nonneg_left hc' hk₀
        have he₂ := mul_le_mul_of_nonneg_right hx₀ (Nat.cast_nonneg (α := ℝ) c)
        split <;> linarith
    · intro hx'
      have hk₁ := mul_le_mul_of_nonneg_left hm₀ hk₀
      rw [hx', Nat.cast_zero]
      split <;> linarith
  · subst c
    have hf₀ : (f:ℝ) ≤ k := by exact_mod_cast hf
    have hfm := mul_le_mul_of_nonneg_left hf₀ hu
    simp only [ite_true]
    constructor
    · split
      · rename_i h
        rw [h]
        nlinarith
      · rename_i h
        have h₀ : (x:ℝ)+1 ≤ k := by exact_mod_cast (show x+1 ≤ k by omega)
        nlinarith [mul_le_mul_of_nonneg_right h₀ hk₀]
    · intro hx'
      rw [hx', Nat.cast_zero]
      split <;> nlinarith
  · have hf₀ : (f:ℝ) ≤ k+1 := by exact_mod_cast hf
    have hfm := mul_le_mul_of_nonneg_left hf₀ hu
    simp only [ite_true, show (0:ℕ) ≠ k by omega, ite_false, Nat.cast_zero]
    constructor <;> intros <;> nlinarith

end FiberBound
