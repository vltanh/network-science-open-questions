module

public import VirialSigns.Mayer
public import VirialSigns.Layer

/-! Finite Lagrange diagonal and the all-order lower bound. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Solving the Lagrange coefficient equations for the renewal weights. -/
theorem weights (w : ℕ → ℝ) (h₁ : diagonal w 1 = 1) (h₂ : diagonal w 2 = 5/8) :
    w 1 = 1 ∧ w 2 = 17/64 ∧ w 3 = 19/96 + diagonal w 3/6 ∧
    w 4 = 3*w 3 - 3613/8192 - 5*diagonal w 4/64 ∧
    w 5 = 4*w 4 - 79*w 3/16 + 4497/10240 + 3*diagonal w 5/80 := by
  have a : w 1 = 1 := by
    norm_num [diagonal,powerCoeff,sum_range_succ] at h₁
    linarith only [h₁]
  have b : w 2 = 17/64 := by
    norm_num [diagonal,powerCoeff,sum_range_succ,a] at h₂
    linarith only [h₂]
  refine ⟨a,b,?_,?_,?_⟩ <;>
    norm_num [diagonal,powerCoeff,sum_range_succ,a,b] <;> ring

theorem mayer_from_diagonal (V : ℝ) (hV : 0 < V) (b w : ℕ → ℝ)
    (hr : Renewal w (fun j : ℕ => (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) / V^j))
    (hw : ∀ j, 0 ≤ w (j+1)) (s t T : ℕ → ℝ)
    (ht : ∀ j, 2 ≤ j → 0 ≤ t j) (hT : ∀ j, 2 ≤ j → 0 ≤ T j)
    (hsum : ∀ j, 2 ≤ j → w j = s j + t j)
    (hl₁ : ∀ j, 3 ≤ j → 7/8*t j + 7/24*T j ≤ s (j+1))
    (hl₂ : ∀ j, 3 ≤ j → 1.104*s (j+1) ≤ t (j+2) - T (j+2))
    (hl₃ : ∀ j, 2 ≤ j → 0.30*s (j+1) ≤ T (j+3))
    (h₁ : diagonal w 1 = 1) (h₂ : diagonal w 2 = 5/8)
    (h₃ : 0.2869425 ≤ diagonal w 3)
    (h₄ : diagonal w 4 < 0.1126)
    (h₅ : 0.01 < diagonal w 5)
    (j : ℕ) :
    7/16 * (25/16*V)^j ≤ (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) := by
  obtain ⟨a,c,d,e,f⟩ := weights w h₁ h₂
  have hg := layer_recurrence w s t T ht hT hsum hl₁ hl₂ hl₃
  exact mayer_estimate V hV b w hr hw hg _ _ _ h₃ h₄ h₅ a c d e f j

end

end VirialSigns
