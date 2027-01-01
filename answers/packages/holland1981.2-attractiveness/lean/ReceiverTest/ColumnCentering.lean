module

public import ReceiverTest.ColumnTransfer

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open ColumnCenter

/-- The centered remainder has a uniform second moment bound above the logarithmic cutoff. See `lem:centering`. -/
theorem columnCentering (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (∫ ω, (columnRemainder (x n) (b n) ω.1 - n*(phi (degree x n)-1))^2 ∂P n)
        ≤ C*n/Real.sqrt (degree x n) := by
  obtain ⟨c,C,hc',hC,h⟩ := id hc
  refine ⟨finalFactor C,final_pos hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with n hn hl'
  intro hd
  obtain ⟨hq,hq',hb,hb',hx⟩ := h n hn
  obtain ⟨hr,hlog⟩ := log_scale hl' hd
  have hm : Control (x n) (b n) C (Real.sqrt (degree x n)) := by
    refine ⟨hn,hC,⟨hc'.trans_le hb,hb'⟩,?_,fun i => (hx i).2,hr,
      Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp hq).le⟩
    intro i
    have hp := (mul_pos hc' hq).trans_le (hx i).1
    exact ⟨hp,(hx i).2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hq' (by linarith))⟩
  exact (to_observations x b P hc hl n).trans_le (hm.square_bound hlog)

end ReceiverTest
