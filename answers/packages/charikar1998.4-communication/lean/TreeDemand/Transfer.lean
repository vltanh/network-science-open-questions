module

public import TreeDemand.Aggregate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeDemand

variable {V : Type}

/-- Recovery estimates for bounded degree cut instances. See `lem:loss`. -/
theorem loss (m K c C O : ℝ) (hm : m ≤ 2*K) (hk : 1 ≤ K)
    (hi : K = c ∨ c+1 ≤ K) (ho : O ≤ C) (hu : O ≤ 68*37*m - 2*37*K + 1)
    (hl : 68*37*m - 2*37*c - 72 ≤ C) : O ≤ 5032*K ∧ K-c ≤ C-O := by
  constructor
  · linarith
  · rcases hi with h|h <;> linarith

/-- Multiplicative loss for arbitrary cut instances. See `thm:gap`. -/
theorem gap (m r K c C O δ : ℝ) (hm : m ≤ 2*K) (hk : 1 ≤ K)
    (hr : 1 ≤ r) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : O ≤ 68*r*m - 2*r*K + 1) (hl : 68*r*m - 2*r*c - 24*m ≤ C)
    (ha : C ≤ (1+δ)*O) : r*(K-c) ≤ (67*δ*r+25)*K := by
  have h0 : 0 ≤ r := by linarith
  have hm' := mul_le_mul_of_nonneg_left hm h0
  have h1 : O ≤ 134*r*K + 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  linarith

end TreeDemand
