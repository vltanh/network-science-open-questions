module

public import BalancedNets.Weights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pairing both allocations of two degrees reduces the change on rectangles to
a product of differences of powers. -/

@[expose] public section

namespace BalancedNets

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (p : Draw V)

/-- Average over two independent rows. -/
noncomputable def pair (a b : ℕ) (f : Finset V → Finset V → ℝ) : ℝ :=
  ∑ A, row p a A * ∑ B, row p b B * f A B

/-- Decrease of a paired failure probability under a unit transfer. -/
noncomputable def delta (a b : ℕ) (f : Finset V → Finset V → ℝ) : ℝ :=
  pair p (a + 1) b f + pair p b (a + 1) f -
    (pair p a (b + 1) f + pair p (b + 1) a f)

/-- Rows inside the given sets form a rectangle in the product sample space. -/
noncomputable def box (U W : Finset V) (A B : Finset V) : ℝ :=
  bit (A ⊆ U ∧ B ⊆ W)

/-- Product form for the change of a rectangular probability. -/
noncomputable def gain (a b : ℕ) (x y : ℝ) : ℝ :=
  x ^ b * y ^ b * (y - x) * (y ^ (a - b) - x ^ (a - b))

lemma pair_box (a b : ℕ) (U W : Finset V) :
    pair p a b (box U W) = cap p U ^ a * cap p W ^ b := by
  rw [← row_cap, ← row_cap, sum_mul_sum]
  simp only [pair, box, bit_and, mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  ring

lemma delta_box {a b : ℕ} (hab : b ≤ a) (U W : Finset V) :
    delta p a b (box U W) = gain a b (cap p U) (cap p W) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [delta, pair_box, gain, Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

lemma gain_diag (a b : ℕ) (x : ℝ) : gain a b x x = 0 := by simp [gain]

lemma gain_mono (a b : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    gain a b x y ≤ gain a b x z := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  unfold gain
  apply mul_le_mul _ (sub_le_sub (pow_le_pow_left₀ hy hyz (a - b)) le_rfl)
    (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _))
    (mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hz _)) (sub_nonneg.mpr (hxy.trans hyz)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyz b) (pow_nonneg hx _))
    (sub_le_sub hyz le_rfl) (sub_nonneg.mpr hxy)
    (mul_nonneg (pow_nonneg hx _) (pow_nonneg hz _))

lemma gain_pos {a b : ℕ} (hab : b < a) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < gain a b x 1 := by
  have hpow := pow_lt_pow_left₀ hx' hx.le (show a - b ≠ 0 by omega)
  exact mul_pos (mul_pos (mul_pos (pow_pos hx _) (pow_pos one_pos _)) (sub_pos.mpr hx'))
    (sub_pos.mpr hpow)

lemma pair_swap (a b : ℕ) (f : Finset V → Finset V → ℝ) :
    pair p a b (fun A B => f B A) = pair p b a f := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  exact mul_left_comm _ _ _

lemma delta_swap (a b : ℕ) (f : Finset V → Finset V → ℝ) :
    delta p a b (fun A B => f B A) = delta p a b f := by
  simp only [delta, pair_swap]
  ring

lemma delta_zero (a b : ℕ) : delta p a b (fun _ _ => 0) = 0 := by
  simp [delta, pair]

private lemma pair_add (a b : ℕ) (f h : Finset V → Finset V → ℝ) :
    pair p a b (fun A B => f A B + h A B) = pair p a b f + pair p a b h := by
  simp only [pair, mul_add, sum_add_distrib]

lemma delta_add (a b : ℕ) (f h : Finset V → Finset V → ℝ) :
    delta p a b (fun A B => f A B + h A B) = delta p a b f + delta p a b h := by
  simp only [delta, pair_add]
  ring

end BalancedNets
