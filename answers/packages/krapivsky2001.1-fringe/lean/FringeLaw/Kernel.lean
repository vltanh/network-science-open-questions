module

public import FringeLaw.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FringeLaw

lemma level_ge (k : ℕ) : 1 ≤ level k := by
  unfold level
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)

lemma level_pos (k : ℕ) : 0 < level k := lt_of_lt_of_le zero_lt_one (level_ge k)

lemma level_add (k : ℕ) :
    level (k+1) = level k + 1 / ((k : ℝ) + 1) := by
  simp only [level, sum_range_succ, add_assoc]

lemma level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop_mono ?_ Real.tendsto_sum_range_one_div_nat_succ_atTop
  intro k
  exact le_add_of_nonneg_left zero_le_one

lemma rate_rewrite (k : ℕ) :
    rate (k+1) = ((k : ℝ) + 1) / (1 + (2 + 1 / ((k : ℝ) + 1)) / level k) := by
  have h := level_pos k
  rw [rate]
  field_simp
  ring

/-- The rate is uniformly positive and below the positive outdegree. See `lem:bounds`. -/
theorem rateBounds (k : ℕ) :
    1 / 7 ≤ rate k ∧ (k ≠ 0 → rate k < k) := by
  cases k with
  | zero => simp [rate]
  | succ n =>
    have h := level_ge n
    have hp := level_pos n
    have hi : 1 / ((n : ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      simp
    rw [rate, Nat.cast_succ]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
    · intro _
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith [show 0 < 1 / ((n : ℝ)+1) by positivity])
        (by positivity)

lemma rate_pos (k : ℕ) : 0 < rate k := lt_of_lt_of_le (by norm_num) (rateBounds k).1

/-- The attachment kernel is strictly increasing. See `lem:monotone`. -/
theorem increasing : StrictMono rate := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => norm_num [rate, level]
  | succ m =>
    have hp := level_pos m
    have hq := level_pos (m+1)
    have h : level m ≤ level (m+1) := by
      rw [level_add]
      exact le_add_of_nonneg_right (by positivity)
    rw [rate_rewrite, rate_rewrite (m+1)]
    calc
      _ < ((m + 1 : ℕ) + 1 : ℝ) / (1 + (2 + 1 / ((m : ℝ)+1)) / level m) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        push_cast
        linarith
      _ ≤ _ := by
        gcongr
        linarith

/-- The ratio of the rate to total degree tends to one. See `lem:slope`. -/
theorem slope :
    Tendsto (fun k : ℕ => rate (k+1) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).add hi).div_atTop level_top
  have hh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh' : Tendsto (fun n : ℕ => 1 / (1 + (2 + 1 / ((n : ℝ)+1)) / level n))
      atTop (𝓝 1) := by
    have hx := hh.div (hh.add h) (by norm_num)
    rw [add_zero, div_one] at hx
    exact hx
  refine hh'.congr fun n => ?_
  rw [rate_rewrite, div_right_comm]
  simp [show (n : ℝ)+1 ≠ 0 by positivity]

end FringeLaw
