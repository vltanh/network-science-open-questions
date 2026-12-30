module

public import ThetaRatio.Growth

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio



/-- Transfer a finite rounding profile to bounded handle scores. See `thm:handle`. -/
theorem handleBound {n : ℕ} (x : Fin n → ℝ) (F H : ℕ → ℝ) (L W : ℝ) (Q : ℕ)
    (hx : ∀ i, x i ≤ 1) (hn : Real.exp L = n) (hl : 0 < L) (hw : 0 < W)
    (hw2 : W^2 ≤ 3 * L) (hwlog : W * Real.log L ≤ 4 * L)
    (hq : 2 ≤ Q) (hlow : 3 * L ≤ Q * W) (hupp : (Q : ℝ) * W ≤ 3 * L + W)
    (hp : profile F H Q) (hh : H Q + 30 ≤ W - 20)
    (hs : ((univ.filter (fun i => 1 / (Q : ℝ) ≤ x i)).card : ℝ) ≤ Real.exp (F Q)) :
    3 * L * (∑ i, x i) ≤ n * (W + 3) := by
  have h₁ := (orderBound F H Q hq hp).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  have h₂ : (Q : ℝ) * W + W - 20 * Q - 20 ≤ 3 * L - 3 * Real.log L := by
    apply le_of_mul_le_mul_left _ hw
    linarith [mul_le_mul_of_nonneg_left hupp hw.le]
  have h₃ : F Q ≤ L - Real.log L := by linarith
  have h₄ := Real.exp_le_exp_of_le h₃
  rw [Real.exp_sub, hn, Real.exp_log hl] at h₄
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have div : 1 / (Q : ℝ) ≤ W / (3 * L) := by
    rw [div_le_div_iff₀ hQ (by positivity)]
    linarith
  have score := (highScores x (1 / Q) (by positivity) hx).trans
    (add_le_add (mul_le_mul_of_nonneg_left div (Nat.cast_nonneg n)) (hs.trans h₄))
  calc
    _ ≤ 3 * L * (n * (W / (3 * L)) + n / L) :=
      mul_le_mul_of_nonneg_left score (by positivity)
    _ = n * (W + 3) := by field_simp

end ThetaRatio
