module

public import PrefixTransport.Gap

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

/-- The residual rule solves the grouped transportation problem whenever feasible. See `thm:optimal`. -/
theorem optimal (P : Problem) (x y c : Table) (hx : Greedy P x)
    (hy : Feasible P y) (hc : Regular P) (hm : Monge P c) :
    Feasible P x ∧ Dominates P x y ∧ value P c y ≤ value P c x := by
  have hf := (feasibility P x hx (feasible_supplies hy) hc (feasible_balanced hy)).1.mp ⟨y, hy⟩
  have hd := (greatest P x hx).2 y (feasible_upper hy)
  refine ⟨hf, hd, sub_nonneg.mp ?_⟩
  rw [gap P x y c hf.2.1 hy.2.1]
  apply sum_nonneg
  intro i hi
  have him := mem_range.mp hi
  apply sum_nonneg
  intro j hj
  have hjn := mem_range.mp hj
  by_cases he : i + 1 = P.m
  · rw [he, margin_top hf.2.1 hy.2.1 hjn, sub_self, mul_zero]
  by_cases hk : j + 1 = P.n
  · rw [hk, margin_left hf.2.1 hy.2.1 him, sub_self, mul_zero]
  apply mul_nonneg _ (sub_nonneg.mpr (hd (i + 1) him (j + 1) hjn))
  linarith only [hm (i + 1) (by omega) i (by omega) (j + 1) (by omega) j (by omega)]

end PrefixTransport
