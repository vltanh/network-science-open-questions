module

public import Isolation.Counting

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Isolation

variable {V : Type} [Fintype V]

/-- A balanced sample with small tail exceeds its truncated mean. See `lem:truncate`. -/
theorem truncate (k δ total tail μ : ℝ) (h : 8 ≤ δ*k)
    (ht : total = 2*k-2) (hs : tail ≤ δ*k/2) (hm : μ ≤ (2-δ)*k) :
    μ + δ*k/4 ≤ total - tail := by
  linarith

/-- Bound the residual factor in the forest ratio. See `lem:deletion`. -/
theorem deletion (w k r : ℝ) (hk : 2 ≤ k) (hw : k+1 ≤ w) (hr : 2 ≤ r) :
    (r-2)*w / (r*k*(k-1)*(w-k)) ≤ w := by
  have h₁ : 1 ≤ k-1 := by linarith
  have h₂ : 1 ≤ w-k := by linarith
  have hr' : 0 < r := by linarith
  have hk' : 0 < k := by linarith
  have ha : r ≤ r*k := by nlinarith
  have hb : r*k ≤ r*k*(k-1) := by nlinarith
  have hc : r*k*(k-1) ≤ r*k*(k-1)*(w-k) := by nlinarith
  have hd : 0 < r*k*(k-1)*(w-k) := by linarith
  rw [div_le_iff₀ hd, mul_comm (r-2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The marked tree bound closes the induction. See `lem:induct`. -/
theorem removeTrees (F A B ε : ℝ) (ha : A ≤ F+B)
    (hb : B ≤ 2*(ε*F)) (hf : 0 ≤ F) (he : ε ≤ 1/2) :
    A ≤ 2*F := by
  nlinarith

/-- The disconnected fraction drops below the required threshold. See `lem:width`. -/
theorem width (C T U : ℝ) (hc : 0 < C) (ht : 0 ≤ T) (hu : 0 ≤ U)
    (h : 2*(T+U) < C) :
    (T+U)/(C+T+U) < 1/3 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

end Isolation
