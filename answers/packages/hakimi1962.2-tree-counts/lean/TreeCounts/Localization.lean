module

public import TreeCounts.Move

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

theorem Step.improves (s : Step p A G) (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (he : energy (deviation p A) ≤ 1/9) (h : V) :
    count h A < count h (A-G) := by
  have hy := s.feasible hp ha
  rw [← not_le, compare_counts hp hy ha,not_le]
  refine det_compare (pos_of_energy (dev_symm hy)
    ((s.energy_le hp ha).trans_lt (by linarith))) (normalized_psd hp ha) ?_
  rw [sub_sub_sub_cancel_left]
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  have hn (i j : V) : 0 ≤ (1-deviation p (A-G))⁻¹ i j *
      (deviation p A j i - deviation p (A-G) j i) := by
    by_cases h0 : G i j = 0
    · have hg : G j i = G i j := s.symm.apply i j
      simp [deviation,hg,h0]
    exact (s.trace_sign hp ha he h0).le
  obtain ⟨i,j,hg⟩ := s.used
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => hn i j) ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun j _ => hn _ j) ⟨j,mem_univ _,s.trace_sign hp ha he hg⟩

theorem small_error {h : V} (hp : ∀ i, 0 < p i) (ha : Maximizes p h A)
    (hy : Feasible p B) (hw : Whole B)
    (hb : energy (deviation p B) ≤ 4 * pairs V / total p)
    (ht : 72 * pairs V ≤ total p) :
    total p * energy (deviation p A) ≤ 8 * pairs V ∧ energy (deviation p A) ≤ 1/9 := by
  have hz := total_pos hp h
  have hm := (compare_counts hp hy ha.toFeasible h).mp (ha.greatest _ hy hw)
  have hs : 72 * (pairs V / total p) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hz,one_mul]
    exact ht
  rw [mul_div_assoc] at hb
  have he := (energy_comparison (normalized_psd hp ha.toFeasible) (dev_symm hy)
    (dev_trace ha.toFeasible) (dev_trace hy) hm hb hs).1
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ hz] at he
    rwa [mul_comm]
  linarith

theorem localization_of_rounding {h : V} (hp : ∀ i, 0 < p i)
    (ha : Maximizes p h A) (hy : Feasible p B) (hw : Whole B)
    (hb : energy (deviation p B) ≤ 4 * pairs V / total p) (i j : V) :
    |A i j - centre p i j| ≤ 18 * pairs V := by
  rcases le_total (total p) (72 * pairs V) with ht|ht
  · have ha' := entry_le_degree ha.toFeasible i j
    have hc' := entry_le_degree (centre_feasible p) i j
    have hu := degree_bound hp i
    exact abs_sub_le_iff.mpr ⟨by linarith [(centre_feasible p).nonneg i j],
      by linarith [ha.nonneg i j]⟩
  obtain ⟨he,hf⟩ := small_error hp ha hy hw hb ht
  have hn : 0 ≤ pairs V := by
    have ht : 0 ≤ ∑ i : V, ∑ j : V, (if i = j then (0:ℝ) else 1) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    rw [pair_sum] at ht
    linarith
  by_contra! hgt
  obtain ⟨G,hG⟩ := find_step hp ha.toFeasible he
    (by linarith : 16 * pairs V < |A i j - centre p i j|)
  exact (hG.improves hp ha.toFeasible hf h).not_ge
    (ha.greatest _ (hG.feasible hp ha.toFeasible) (hG.whole ha.integral))

end TreeCounts
