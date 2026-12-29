module

public import FasterClock.Counting

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FasterClock



/-- Combining the heat comparison and the accelerated time estimate. See `thm:fixed`. -/
theorem fixedStart {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (w : ι → ℝ) (l c : κ → ℝ) (h k : ι → ℝ → ℝ)
    (H : controlled w l c h k) (f g : ι → ℝ) (s u T : ℝ)
    (hs : 0 ≤ s) (hu : u/2 ≤ T) (hc : (∑ j, c j) ≤ 1/4)
    (ht : 1 ≤ u → ∀ i, ∃ t, u/2 ≤ t ∧ t ≤ T ∧ (g i)^2 ≤ h i t ^ 2)
    (v x z : τ → ℝ) (hx : ∀ i, x i ≤ v i)
    (hf : mass w f ≤ ∑ i, Real.exp (-2*s*v i) * (z i)^2)
    (b : ℕ → ℝ) (N : ℕ) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ j < 9, b j ≤ 1) (h₉ : b 9 ≤ 1/3)
    (htail : ∀ j ≥ 9, b (j+1) ≤ (4/5)*b j)
    (hz : (∑ i, Real.exp (-2*s*x i) * (z i)^2) ≤ ∑ j ∈ range N, b j)
    (hd : |∑ i, w i * f i * g i| ≤ 1) :
    |∑ i, w i * f i * g i| ≤ Real.exp (1/2) * Real.exp (-u/2) := by
  apply tv _ _ (abs_nonneg _) hd
  intro h₁
  have hh := ((hf.trans (diagonal v x z s hs hx)).trans hz).trans
    (majorant b hb hp h₉ htail N)
  have hm : 0 ≤ mass w f := sum_nonneg fun i _ => mul_nonneg (H.1 i) (sq_nonneg _)
  rw [sq_abs]
  apply (transfer w l c h k H (u/2) T (by linarith) hu f g (ht h₁)).trans
  rw [show -2*(u/2) = -u by ring]
  have h₂ := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-u)).le
  apply (mul_le_mul_of_nonneg_left h₂ hm).trans
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ Real.exp (-u)*(1/4) by positivity)).trans
  exact le_of_eq (by ring)

end FasterClock
