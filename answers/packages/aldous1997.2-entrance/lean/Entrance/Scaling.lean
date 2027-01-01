module

public import Entrance.Profiles

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

private theorem moment_two (A : GraphArray) (n : ℕ) : 0 < moment 2 (A.x n) :=
  sum_pos (fun i _ => pow_pos (A.pos n i) _) ⟨⟨0, A.row n⟩, mem_univ _⟩

private theorem scale_shrinks (A : GraphArray) (t : ℝ) (ha : Scaling A t) :
    Tendsto (fun n => moment 2 (A.x n)) atTop (𝓝 (0 : ℝ)) := by
  have hl := ha.2.2.const_mul 2
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun n => (moment_two A n).le) ?_
  filter_upwards [ha.1.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn
  have hm := moment_two A n
  have hm3 : moment 3 (A.x n) ≤ largest (A.x n) * moment 2 (A.x n) := by
    unfold moment
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (A.x n) hi))) (sq_nonneg _)
  change 1 / 2 < moment 3 (A.x n) / moment 2 (A.x n) ^ 3 at hn
  have hd := (lt_div_iff₀ (pow_pos hm 3)).mp hn
  change moment 2 (A.x n) ≤ 2 * (largest (A.x n) / moment 2 (A.x n))
  rw [← mul_div_assoc, le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ hm
  linarith

/-- The entrance conditions imply a pure Brownian exploration profile. See `cor:reference`. -/
theorem scaledProfile (A : GraphArray) (t : ℝ) (ha : Scaling A t) :
    Tendsto A.q atTop atTop ∧ Profile A.N A.x A.q id t 1 (fun _ => 0) := by
  have hs := scale_shrinks A t ha
  have hi : Tendsto (fun n => 1 / moment 2 (A.x n)) atTop atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs, Eventually.of_forall (moment_two A)⟩)
  have hq : Tendsto A.q atTop atTop := by simpa using ha.2.1.add_atTop hi
  have hs' : Tendsto (fun n => A.q n * moment 2 (A.x n)) atTop (𝓝 1) := by
    have h := (ha.2.1.mul hs).add (tendsto_const_nhds (x := (1:ℝ)))
    rw [mul_zero, zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hm := (moment_two A n).ne'
    change (A.q n - 1 / moment 2 (A.x n)) * moment 2 (A.x n) + 1 = _
    rw [sub_mul, div_mul_cancel₀ _ hm, sub_add_cancel]
  refine ⟨hq, ⟨?_, ?_, ?_, fun _ => le_rfl, antitone_const, by simp, by simp [jumpCubic]⟩⟩
  · have h := ha.2.1.mul hs'
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hm := (moment_two A n).ne'
    change (A.q n - 1 / moment 2 (A.x n)) * (A.q n * moment 2 (A.x n)) =
      (A.q n)^2 * moment 2 (A.x n) - A.q n
    field_simp
  · have h := ha.1.mul (hs'.pow 3)
    rw [one_pow, one_mul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hm := (moment_two A n).ne'
    change moment 3 (A.x n) / moment 2 (A.x n)^3 * (A.q n * moment 2 (A.x n))^3 =
      (A.q n)^3 * moment 3 (A.x n)
    field_simp
  · intro i
    have h : Tendsto (fun n => A.q n * largest (A.x n)) atTop (𝓝 0) := by
      have h := hs'.mul ha.2.2
      rw [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      have hm := (moment_two A n).ne'
      change A.q n * moment 2 (A.x n) * (largest (A.x n) / moment 2 (A.x n)) = _
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · intro n
      change 0 ≤ A.q n * ranked (A.x n) i
      refine mul_nonneg (A.rate n).le ?_
      unfold ranked
      split
      · exact (A.pos n _).le
      · exact le_rfl
    · intro n
      apply mul_le_mul_of_nonneg_left _ (A.rate n).le
      apply le_max'
      unfold ranked
      split
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
      · exact mem_insert_self _ _

end Entrance
