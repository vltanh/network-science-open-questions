module

public import Entrance.ForwardTail

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Fluctuation
namespace Estimates

variable {n : ℕ} {z : Fin n → ℝ} {T η : ℝ}

lemma deviation (hz : ∀ i, 0 < z i) (hT : 0 ≤ T) :
    Integrable (fun a => (leftover z a T - center z T)^2) (clocks z) ∧
    (∫ a, (leftover z a T - center z T)^2 ∂clocks z) ≤ meanSquareTail z T := by
  let := is_prob hz
  have h₁ : Integrable (fun a => leftover z a T) (clocks z) ∧
      (∫ a, leftover z a T ∂clocks z) = center z T := weighted_tail hz hT z
  have h₂ := square_bound hz hT
  simp only [sub_sq]
  have hm : Integrable (fun a => 2 * leftover z a T * center z T) (clocks z) :=
    (h₁.1.const_mul 2).mul_const _
  refine ⟨(h₂.1.sub hm).add (integrable_const _), ?_⟩
  have hd : Integrable (fun a => leftover z a T ^ 2 - 2 * leftover z a T * center z T)
      (clocks z) := h₂.1.sub hm
  rw [integral_add hd (integrable_const _),integral_sub h₂.1 hm,
    integral_mul_const,integral_const_mul,h₁.2,integral_const,probReal_univ,one_smul]
  linarith only [h₂.2]

lemma work_lower (hz : ∀ i, 0 < z i) (a : Fin n → ℝ) :
    T * meanSquareTail z T ≤ work z a T + (leftover z a T - center z T) := by
  unfold work marked leftover center meanSquareTail
  rw [sum_filter,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (T*z i))
    (mul_nonneg (hz i).le (Real.exp_pos (-(T*z i))).le)
  rw [mul_comm (Real.exp _) (z i * _), mul_assoc (z i),← Real.exp_add,neg_add_cancel,
    Real.exp_zero, mul_one] at h
  by_cases h' : a i ≤ T
  · rw [ite_eq_left h',ite_eq_right (not_lt.mpr h')]
    linarith only [h]
  · rw [ite_eq_right h',ite_eq_left (lt_of_not_ge h')]
    linarith only [h]

lemma mass_lower (hz : ∀ i, 0 < z i) (a : Fin n → ℝ) (T : ℝ) :
    ∑ i, z i ^ 2 ≤ missed z a T + (work z a T)^2 := by
  have he : ∑ i, z i ^ 2 = missed z a T + ∑ i ∈ marked a T, z i ^ 2 := by
    rw [missed,marked,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge T (a i) with h|h
    · rw [ite_eq_left h,ite_eq_right (not_le.mpr h),add_zero]
    rw [ite_eq_right (not_lt.mpr h),ite_eq_left h,zero_add]
  rw [he,work,sq,sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  rw [mul_sum,sq]
  exact single_le_sum (f := fun j => z i * z j)
    (fun j _ => mul_nonneg (hz i).le (hz j).le) hi

def clip (η u : ℝ) := min 1 (max 0 (2*u/η))

lemma clip_nonneg (η u : ℝ) : 0 ≤ clip η u := le_min zero_le_one (le_max_left _ _)

lemma clip_bound (η u : ℝ) : |clip η u| ≤ 1 := by
  rw [abs_of_nonneg (clip_nonneg η u)]
  exact min_le_left _ _

lemma clip_one {w : ℝ} (hT : 0 < T) (hη : 0 < η) (hw : T*η/2 ≤ w) :
    clip η (w/T) = 1 := by
  refine min_eq_left (le_max_of_le_right ?_)
  rw [le_div_iff₀ hη,← mul_div_assoc,le_div_iff₀ hT]
  linarith only [hw]

lemma clip_int (hz : ∀ i, 0 < z i) (η T : ℝ) :
    Integrable (fun a => clip η (work z a T / T)) (clocks z) := by
  let := is_prob hz
  have hm : Measurable (fun a => work z a T) :=
    measurable_work z (a := id) (fun i => measurable_pi_apply i) measurable_const
  apply Integrable.of_bound (C := 1) _ (Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs]
    exact clip_bound η _)
  unfold clip
  fun_prop

lemma high_tail (hz : ∀ i, 0 < z i) (hT : 0 < T) (hη : 0 < η) (ht : 8 ≤ T^2*η)
    (hh : η ≤ meanSquareTail z T) :
    1 ≤ 2 * ∫ a, clip η (work z a T / T) ∂clocks z := by
  let := is_prob hz
  let H := meanSquareTail z T
  have hp : 0 < H := hη.trans_le hh
  let b := (T*H/2)^2
  have hb : 0 < b := by unfold b; positivity
  have hb' : 2*H ≤ b := by
    have h : 8 ≤ T^2*H := ht.trans (by gcongr)
    unfold b
    linarith only [mul_le_mul_of_nonneg_right h hp.le]
  have hdev := deviation hz hT.le
  have hc := clip_int hz η T
  have hm : Integrable (fun a => b * clip η (work z a T/T)) (clocks z) := hc.const_mul b
  have hl : (∫ _ : Row n, b ∂clocks z) ≤
      ∫ a, b * clip η (work z a T/T) + (leftover z a T - center z T)^2 ∂clocks z := by
    apply integral_mono (integrable_const _) (hm.add hdev.1)
    intro a
    simp only [Pi.add_apply]
    by_cases h : T * η / 2 ≤ work z a T
    · rw [clip_one hT hη h, mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hL : T * H / 2 ≤ leftover z a T - center z T := by
      change η ≤ H at hh
      have h' : T*H ≤ work z a T + (leftover z a T - center z T) := work_lower hz a
      linarith only [h, h', mul_le_mul_of_nonneg_left hh hT.le]
    exact (pow_le_pow_left₀ (by positivity) hL 2).trans
      (le_add_of_nonneg_left (mul_nonneg hb.le (clip_nonneg _ _)))
  rw [integral_const,probReal_univ,one_smul,integral_add hm hdev.1,integral_const_mul] at hl
  apply le_of_mul_le_mul_left _ hb
  have hj : _ ≤ H := hdev.2
  linarith only [hl,hj,hb']

lemma small_tail (hz : ∀ i, 0 < z i) (hT : 0 < T) (hη : 0 < η)
    (hh : meanSquareTail z T ≤ η)
    (hg : 2*η+(T*η/2)^2 ≤ ∑ i, z i ^ 2) :
    1 ≤ 2 * ∫ a, clip η (work z a T / T) ∂clocks z := by
  let := is_prob hz
  have hu : Integrable (fun a => missed z a T) (clocks z) ∧
      (∫ a, missed z a T ∂clocks z) = meanSquareTail z T :=
    weighted_tail hz hT.le fun i => z i ^ 2
  have hm : Integrable (fun a => 2*η * clip η (work z a T/T)) (clocks z) :=
    (clip_int hz η T).const_mul _
  have hl : (∫ _ : Row n, 2*η ∂clocks z) ≤
      ∫ a, 2*η * clip η (work z a T/T) + missed z a T ∂clocks z := by
    apply integral_mono (integrable_const _) (hm.add hu.1)
    intro a
    simp only [Pi.add_apply]
    by_cases h : T * η / 2 ≤ work z a T
    · rw [clip_one hT hη h, mul_one]
      apply le_add_of_nonneg_right
      unfold missed
      exact sum_nonneg fun i _ => by split <;> positivity
    have hw : 0 ≤ work z a T := sum_nonneg fun i _ => (hz i).le
    have hs := pow_le_pow_left₀ hw (not_le.mp h).le 2
    exact (show 2*η ≤ missed z a T from by
      linarith only [hg,hs,mass_lower hz a T]).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (clip_nonneg _ _)))
  rw [integral_const,probReal_univ,one_smul,integral_add hm hu.1,
    integral_const_mul,hu.2] at hl
  apply le_of_mul_le_mul_left _ hη
  linarith only [hl,hh]

end Estimates
end Forward
end Entrance
