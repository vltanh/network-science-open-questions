module

public import Pitch.Dimension

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


/-- Linear tests are sums of the readings from each traversal. See `lem:readings`. -/
theorem readings {E O : Type} [Fintype E] [Fintype O]
    (edge : O → E) (z : O → ℝ) (r : E → ℝ) :
    ∑ e, r e * collect edge z e = ∑ i, r (edge i) * z i := by
  unfold collect
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

lemma sum_collect {E O : Type} [Fintype E] [Fintype O] (edge : O → E) (z : O → ℝ) :
    ∑ e, collect edge z e = ∑ i, z i := by
  simpa using readings edge z (fun _ => 1)

end Pitch
