module

public import SpectralMatching.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V]
variable {P W : V → V → ℝ} {σ : V → V} {β t ρ ε d : ℝ}

namespace Switching

theorem column_sum (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (σ : V → V) (k : ℕ) (z : V) :
    ∑ x, unrestricted P σ k x z = 1 := by
  have col (z : V) : ∑ x, P x z = 1 := by simp_rw [fun x => sym x z]; exact row z
  induction k with
  | zero => exact col _
  | succ k ih =>
    simp only [unrestricted]
    rw [sum_comm]
    simp_rw [← sum_mul, col, one_mul]
    exact ih

theorem mix (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hi : Function.Involutive σ) (ht : Fintype.card V * t = 1)
    (k : ℕ) (z : V) :
    ∑ x, (unrestricted P σ k x z - t)^2 ≤ (ρ^2)^k * β := by
  have centered (j : ℕ) : ∑ x, (unrestricted P σ j x z - t) = 0 := by
    rw [sum_sub_distrib, column_sum sym row, sum_const, card_univ, nsmul_eq_mul, ht, sub_self]
  induction k with
  | zero =>
    have h (x : V) : (unrestricted P σ 0 x z - t)^2 ≤
        β * unrestricted P σ 0 x z - 2 * t * (unrestricted P σ 0 x z - t) := by
      rw [unrestricted]
      nlinarith [mul_le_mul_of_nonneg_right (cap x (σ z)) (hp x (σ z)), sq_nonneg t]
    refine (sum_le_sum fun x _ => h x).trans ?_
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, centered, column_sum sym row]
    simp
  | succ k ih =>
    let f (y : V) := unrestricted P σ k y z - t
    let e : V ≃ V := ⟨σ, σ, hi, hi⟩
    have g := gap (fun y => f (e y)) ((e.sum_comp f).trans (centered k))
    rw [e.sum_comp (fun y => f y ^ 2)] at g
    have h (x : V) :
        (∑ y, P x y * f (e y)) = unrestricted P σ (k+1) x z - t := by
      rw [← e.sum_comp (fun y => P x y * f (e y))]
      change ∑ y, P x (σ y) * f (σ (σ y)) = _
      simp only [hi _, f, mul_sub, sum_sub_distrib, ← sum_mul, perm_row row hi, one_mul,
        unrestricted]
    simp_rw [h] at g
    rw [pow_succ', mul_assoc]
    exact g.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

variable [DecidableEq V]

theorem spectral_bridge (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hi : Function.Involutive σ) (ht : Fintype.card V * t = 1)
    (k : ℕ) (he : 0 ≤ ε) (mixing : (ρ^2)^k * β ≤ ε^2)
    (x z : V) (ne : x ≠ z) (hn : σ x ≠ z) :
    t - ε - k * ((k : ℝ) + 3) * β^2 ≤ bridge P σ (k+1) ∅ x z ∧
      bridge P σ (k+1) ∅ x z ≤ t + ε := by
  have variance := (mix sym row hp cap gap hi ht k z).trans mixing
  have hx := (single_le_sum (s := univ)
    (f := fun i => (unrestricted P σ k i z - t)^2)
    (fun _ _ => sq_nonneg _) (mem_univ x)).trans variance
  obtain ⟨h1,h2⟩ := abs_le.mp (abs_le_of_sq_le_sq hx he)
  have h3 := collision_loss hp cap row hi k ∅ x z (notMem_empty _) (notMem_empty _) ne hn
  simp only [card_empty, Nat.cast_zero, zero_add] at h3
  exact ⟨by linarith, (simple_le hp σ k ∅ x z).trans (by linarith)⟩

end Switching

variable [DecidableEq V]

/-- A finite spectral test for positive perfect matching weight and explicit bounds on
the ratio. Here t is reciprocal order and the edge weights are W = dP. -/
theorem spectral_ratio (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : ρ^2 ≤ 1) (ht : Fintype.card V * t = 1) (k : ℕ)
    (he : 0 ≤ ε) (mixing : (ρ^2)^k * β ≤ ε^2)
    (L : ℝ) (hL : L = t - ε - ((k : ℝ)+1) * (k+4) * β^2) (hl : 0 < L) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (t + ε + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * ((t + ε) / L) / d := by
  have mix' : (ρ^2)^(k+1) * β ≤ ε^2 := by
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left mixing (sq_nonneg _)).trans
      (mul_le_of_le_one_left (sq_nonneg _) hρ)
  have fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π (k+2) ∅ a b ∧ bridge P π (k+2) ∅ a b ≤ t + ε := by
    intro π hi a b h h'
    have bnd := Switching.spectral_bridge sym row hp cap gap hi ht (k+1) he mix' a b h h'
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 3 = k + 4 by ring, ← hL] at bnd
    exact bnd
  have hz := partition_pos (n := k+2) even sym hp
    (fun π hi a b h h' => hl.trans_le (fwd π hi a b h h').1)
  constructor
  · rw [partition_scalar scale]
    exact mul_pos (pow_pos hd _) hz
  refine near_switch_bounds even sym hp cap scale hd (n := k+2) (by omega) hl fwd ?_
  intro π hi a b h h'
  have bnd := Switching.spectral_bridge sym row hp cap gap hi ht k he mixing a b h h'
  have aux : L ≤ t - ε - k * ((k : ℝ)+3) * β^2 := by
    rw [hL]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [Nat.cast_nonneg k (α := ℝ)]
  exact ⟨aux.trans bnd.1, bnd.2⟩

end SpectralMatching
