module

public import Shrink.Mergers

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- The load on an internal edge is bounded by the demands touching its endpoints. See `lem:routes`. -/
theorem congestion (I : Type) [Fintype I] (f : I → I → ℝ) (r : I → I → I → ℝ)
    (u v : I) (D m : ℝ) (hm : 0 < m)
    (hr : ∀ i j k, r i j k * m ≤ f i j)
    (hs : ∀ i, (∑ j, f i j) + (∑ j, f j i) ≤ D) :
    (∑ j, (r u j v + r j u v + r v j u + r j v u)) ≤ 2 * D / m := by
  rw [le_div_iff₀ hm, sum_mul]
  calc
    _ ≤ ∑ j, (f u j + f j u + (f v j + f j v)) := by
      refine sum_le_sum fun j _ => ?_
      linarith [hr u j v, hr j u v, hr v j u, hr j v u]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      linarith [hs u, hs v]

end Shrink
