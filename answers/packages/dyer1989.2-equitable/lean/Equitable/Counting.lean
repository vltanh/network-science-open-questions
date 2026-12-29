module

public import Equitable.Pivot

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- A lower count bound transfers a weighted average. See `lem:transfer`. -/
theorem transfer (V : Type) [Fintype V] (N M W : V → ℝ) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hw : ∀ v, 0 ≤ W v)
    (he : ∀ v, N v ≤ M v) (hc : s * (∑ v, M v) ≤ ∑ v, N v)
    (ha : ∑ v, M v * W v ≤ r * ∑ v, M v) :
    s * (∑ v, N v * W v) ≤ r * ∑ v, N v := by
  have hd : ∑ v, N v * W v ≤ r * ∑ v, M v :=
    le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (hw i)) ha
  linarith [mul_le_mul_of_nonneg_left hd hs.le, mul_le_mul_of_nonneg_left hc hr]

end Equitable
