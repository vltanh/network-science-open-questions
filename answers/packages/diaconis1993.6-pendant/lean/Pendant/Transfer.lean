module

public import Pendant.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- Pointwise mass comparison transfers a Poincaré inequality through an unweighted comparison. See `thm:transfer`. -/
theorem transfer {X Y : Type} (v u : X → ℝ → ℝ) (e : X → ℝ)
    (w z : Y → ℝ → ℝ) (E : Y → ℝ) (s D a : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hD : 0 < D)
    (hv : ∀ f c, s * u f c ≤ v f c) (hw : ∀ f c, w f c ≤ D * z f c)
    (h : ∀ b : ℝ, Controls u e b → Controls z E b)
    (hg : Controls v e a) : Controls w E (s*a/D) := by
  have hu : Controls u e (s*a) := by
    intro f
    obtain ⟨c, hc⟩ := hg f
    refine ⟨c, le_trans ?_ hc⟩
    rw [mul_comm s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv f c) ha
  intro f
  obtain ⟨c,hc⟩ := h _ hu f
  refine ⟨c,?_⟩
  calc
    _ ≤ s*a/D*(D*z f c) := mul_le_mul_of_nonneg_left (hw f c) (by positivity)
    _ = s*a*z f c := by field_simp
    _ ≤ _ := hc

end Pendant
