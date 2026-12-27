module

public import LevelGrowth.Products

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

private theorem round_step (q : ℕ) (f : ℕ → ℝ)
    (hc : ∀ n, delta f (n + 1) ≤ delta f n) (n : ℕ) :
    ⌈(q : ℝ) ^ (n + 2) * delta f (n + 1)⌉₊ ≤ q * ⌈(q : ℝ) ^ (n + 1) * delta f n⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, pow_succ' (q : ℝ) (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hc n) (by positivity)).trans (Nat.le_ceil _)) (by positivity)

/-- Rounding the increments has a bounded cumulative error after normalization. See `thm:round`. -/
theorem roundProfile (q : ℕ) (hq : 2 ≤ q) (f : ℕ → ℝ)
    (hm : ∀ n, 0 ≤ delta f n) (hc : ∀ n, delta f (n + 1) ≤ delta f n) :
    ∃ c, Realizes q c ∧ ∀ n, (q : ℝ) ^ n * (1 + f n - f 0) ≤ (c n : ℝ) ∧
      (c n : ℝ) ≤ (q : ℝ) ^ n * (1 + f n - f 0) + ((q : ℝ) ^ n - 1) / (q - 1) := by
  let b (n : ℕ) := ⌈(q : ℝ) ^ (n + 1) * delta f n⌉₊
  obtain ⟨c, h, h₀, hs⟩ := marker q b (round_step q f hc)
  refine ⟨c, h, ?_⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have lo : (q : ℝ) ^ (n + 1) * delta f n ≤ b n := Nat.le_ceil _
    have hi : (b n : ℝ) < (q : ℝ) ^ (n + 1) * delta f n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hm n))
    rw [hs n, Nat.cast_add, Nat.cast_mul]
    unfold delta at lo hi
    rw [pow_succ] at lo hi ⊢
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 (Nat.cast_nonneg (α := ℝ) q), lo]
    · have hne : (q : ℝ) - 1 ≠ 0 := by linarith
      have geom : ((q : ℝ) ^ n * q - 1) / (q - 1) =
          q * (((q : ℝ) ^ n - 1) / (q - 1)) + 1 := by
        field_simp
        ring
      rw [geom]
      linarith only [mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α := ℝ) q), hi]

end LevelGrowth
