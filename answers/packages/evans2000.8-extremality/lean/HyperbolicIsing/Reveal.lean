module

public import HyperbolicIsing.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HyperbolicIsing

variable {V : Type}

/-- Sum the mixed increments of two centered reveal martingales. See `lem:reveal`. -/
theorem reveals {I : Type} [Fintype I] (p : I → ℝ) (f g : ℕ → I → ℝ)
    (b : ℕ → ℝ) (n : ℕ) (h₀ : bilinear p (f 0) (g 0) = 0)
    (hf : ∀ k < n, bilinear p (incr f k) (g k) = 0)
    (hg : ∀ k < n, bilinear p (f k) (incr g k) = 0)
    (hb : ∀ k < n, bilinear p (incr f k) (incr g k) ≤ b k) :
    bilinear p (f n) (g n) ≤ ∑ k ∈ range n, b k := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have ind := ih (fun k h => hf k (by omega)) (fun k h => hg k (by omega))
      (fun k h => hb k (by omega))
    have he : bilinear p (f (n+1)) (g (n+1)) = bilinear p (f n) (g n) +
        bilinear p (incr f n) (g n) + bilinear p (f n) (incr g n) +
        bilinear p (incr f n) (incr g n) := by
      simp only [bilinear, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold incr; ring
    rw [he, hf n (by omega), hg n (by omega), sum_range_succ]
    linarith only [ind, hb n (by omega)]

/-- Bound all shell sums through products of directional sums. See `lem:shell`. -/
theorem shells (S D : ℕ → ℝ) (A B : ℝ)
    (hs : BddAbove (Set.range S)) (hd : BddAbove (Set.range D))
    (ha : 0 < A) (hb : 0 < B)
    (hp : ∀ n, D n ^ 2 ≤ A * (⨆ m, S m))
    (hm : ∀ n, S n ≤ B * (⨆ m, D m)) :
    ∀ n, S n ≤ A * B ^ 2 := by
  have h₁ : (⨆ m, S m) ≤ B * (⨆ m, D m) := ciSup_le hm
  have h₂ : (⨆ m, D m) ≤ A*B := by
    by_contra! h
    obtain ⟨n,hn⟩ : ∃ n, (A*B + (⨆ m, D m)) / 2 < D n := by
      by_contra! h₀
      linarith only [h, ciSup_le h₀]
    have h₃ := (hp n).trans (mul_le_mul_of_nonneg_left h₁ ha.le)
    have h₄ := le_ciSup hd n
    have h₅ : 0 ≤ (D n - A*B)^2 := sq_nonneg _
    have h₆ := mul_lt_mul_of_pos_left hn (mul_pos ha hb)
    linarith only [h₃,h₄,h₅,h₆]
  intro n
  have := mul_le_mul_of_nonneg_left h₂ hb.le
  linarith only [(le_ciSup hs n).trans h₁, this]

end HyperbolicIsing
