module

public import TuranTriples.Blocks

@[expose] public section

namespace TuranTriples

open Finset

/-- The envelope for the one-parameter choice of Ma and Zhao. -/
theorem envelope {ε : ℝ} (he : 316 * ε < 1/2) (h : 0 ≤ ε) :
    maZhao ε ≤ (162 / 4) * (486 / (24 * 29564^2))^3 := by
  let t : ℝ := 486 / (24 * 29564^2)
  have ht : 0 < t := by unfold t; norm_num
  have hs : 0 < (1 : ℝ)/2 - 316 * ε := sub_pos.mpr he
  have hs' : 1/2 - 316 * ε ≤ 1/2 := by linarith
  have hu := div_le_div_of_nonneg_left
    (show 0 ≤ (3 : ℝ) * (152 * (389 / 2))^2 * ε^4 by positivity) hs hs'
  have hv : 0 ≤ 6 * 29564^2 * (ε - t)^2 *
      (ε^2 + 2/3*t*ε + 1/3*t^2) := by positivity
  unfold maZhao
  refine (sub_le_sub_left hu _).trans ?_
  apply sub_nonneg.mp
  convert hv using 1
  unfold t
  ring

theorem comparison {ε : ℝ} (h : 0 ≤ ε) (he : 316 * ε < 1 / 2) :
    maZhao ε < 504 / (10 : ℝ) ^ 24 ∧
    500000000 * maZhao ε < gain₅ ∧ 80000000 * maZhao ε < gain₆ := by
  have hb : maZhao ε < 504 / (10 : ℝ) ^ 24 :=
    (envelope he h).trans_lt (by norm_num)
  refine ⟨hb, ?_, ?_⟩
  · exact (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ) < 500000000)).trans
      (by norm_num [gain₅])
  · exact (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ) < 80000000)).trans
      (by norm_num [gain₆])

end TuranTriples
