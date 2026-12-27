module

public import SpectralMatching.Budget
import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P W : V → V → ℝ} {σ : V → V} {β t ρ d : ℝ}

/-- Bounds on entries of products at each length. -/
noncomputable def envelope (t β ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => β
  | k+2 => t + β * ρ^k

namespace Switching

theorem smooth (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : 0 ≤ ρ) (ht : Fintype.card V * t = 1) (hi : Function.Involutive σ)
    (k : ℕ) (x z : V) :
    |walk P σ (k+2) x z - t| ≤ β * ρ^k := by
  have hβ := (hp x z).trans (cap x z)
  have h : ∑ y, P x (σ y)^2 ≤ β := by
    have h' := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (cap x (σ y)) (hp x (σ y))
    rw [← sum_mul, perm_row row hi, one_mul] at h'
    simpa only [sq] using h'
  have eq : walk P σ (k+2) x z - t =
      ∑ y, P x (σ y) * (unrestricted P σ k y z - t) := by
    simp only [walk, unrestricted, mul_sub, sum_sub_distrib, ← sum_mul, perm_row row hi, one_mul]
  rw [eq]
  apply abs_le_of_sq_le_sq _ (mul_nonneg hβ (pow_nonneg hρ _))
  refine (sum_mul_sq_le_sq_mul_sq univ (fun y => P x (σ y))
    (fun y => unrestricted P σ k y z - t)).trans ?_
  refine (mul_le_mul h (mix sym row hp cap gap hi ht k z)
    (sum_nonneg fun _ _ => sq_nonneg _) hβ).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul, ← mul_assoc, mul_right_comm β, sq β]

theorem bridge_interval (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : 0 ≤ ρ) (ht : Fintype.card V * t = 1) (hi : Function.Involutive σ)
    (k : ℕ) (x z : V) (hx : x ≠ z) (hn : σ x ≠ z) :
    t - β * ρ^k - budget (envelope t β ρ) (k+2) 0 ≤ bridge P σ (k+2) ∅ x z ∧
      bridge P σ (k+2) ∅ x z ≤ t + β * ρ^k := by
  have h : ∀ m a b, walk P σ m a b ≤ envelope t β ρ m := by
    rintro (_|_|m) a b
    · simp [walk, envelope]; split <;> simp
    · exact cap _ _
    · rw [envelope]
      have := (abs_le.mp (smooth sym row hp cap gap hρ ht hi m a b)).2
      linarith
  have loss := budget_loss hp sym row hi h x z hx hn (k+2)
  have down := (abs_le.mp (smooth sym row hp cap gap hρ ht hi k x z)).1
  exact ⟨by linarith, (simple_le hp σ (k+1) ∅ x z).trans (h (k+2) x z)⟩

end Switching

/-- A computable test using both outer transition lengths at each possible collision. -/
theorem spectral_budget (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : 0 ≤ ρ) (ht : Fintype.card V * t = 1) (k : ℕ)
    (L U : ℝ) (hl : 0 < L)
    (forward : L ≤ t - β * ρ^(k+1) - budget (envelope t β ρ) (k+3) 0)
    (reverse : L ≤ t - β * ρ^k - budget (envelope t β ρ) (k+2) 0)
    (uf : t + β * ρ^(k+1) ≤ U) (ur : t + β * ρ^k ≤ U) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by
  have fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π (k+3) ∅ a b ∧ bridge P π (k+3) ∅ a b ≤ U := by
    intro π hi a b h h'
    have bnd := Switching.bridge_interval sym row hp cap gap hρ ht hi (k+1) a b h h'
    exact ⟨forward.trans bnd.1, bnd.2.trans uf⟩
  have hz := partition_pos (n := k+3) even sym hp
    (fun π hi a b h h' => hl.trans_le (fwd π hi a b h h').1)
  constructor
  · rw [partition_scalar scale]
    exact mul_pos (pow_pos hd _) hz
  refine near_switch_bounds even sym hp cap scale hd (n := k+3) (by omega) hl fwd ?_
  intro π hi a b h h'
  have bnd := Switching.bridge_interval sym row hp cap gap hρ ht hi k a b h h'
  exact ⟨reverse.trans bnd.1, bnd.2.trans ur⟩

end SpectralMatching
