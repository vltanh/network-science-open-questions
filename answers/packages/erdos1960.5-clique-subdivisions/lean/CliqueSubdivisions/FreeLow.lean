module

public import CliqueSubdivisions.FreeStrip

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {n m : ℕ} {z w : ℝ}

lemma inv_sqrt_sum (B : ℕ) :
    ∑ m ∈ range B, 1 / √(m+1:ℝ) ≤ 2 * √(B:ℝ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,Nat.cast_add, Nat.cast_one]
    refine le_trans (add_le_add_left ih _) ?_
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [sq_sqrt (by positivity : (0:ℝ) ≤ B+1),
      sq_sqrt (Nat.cast_nonneg B : (0:ℝ) ≤ B),sq_nonneg (√(B+1:ℝ)-√(B:ℝ))]

lemma low_count (hw : 0 < w) (hz : Small z) (hc : parameter z = n*w)
    (hx : radius w m < 49*z/100) :
    (m:ℝ) ≤ n*z^2 := by
  have h₀ : 0 ≤ radius w m := sqrt_nonneg _
  have h₁ : 1 ≤ n*w := hc ▸ hz.one
  have h₂ := pow_le_pow_left₀ h₀ hx.le 2
  rw [radius_sq hw m] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n),
    show 0 ≤ (n:ℝ)*z^2 by positivity]

lemma low_sum (hn : 0 < n) (hw : 0 < w) (hz : Small z) (hc : parameter z = n*w)
    (B : ℕ) :
    (∑ m ∈ range B, if radius w m < 49*z/100 then strip n m w 0 else 0) ≤
      (216 * exp 3 * √n / ((n:ℝ) ^ (2/3:ℝ)) * exp (-(n*z^3/4000))) *
      (2*√(n*z^2+1)) := by
  let C := 216 * exp 3 * √n / ((n:ℝ) ^ (2/3:ℝ)) * exp (-(n*z^3/4000))
  have hC : 0 ≤ C := by unfold C; positivity
  let I := (range B).filter fun m => radius w m < 49*z/100
  have hi : I ⊆ range (⌊n*z^2⌋₊+1) := by
    intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (low_count hw hz hc (mem_filter.mp hm).2)))
  rw [← sum_filter]
  calc
    _ ≤ ∑ m ∈ I, C * (1 / √(m+1:ℝ)) := by
      exact sum_le_sum fun m hm => low_strip hn hw hz hc (mem_filter.mp hm).2
    _ ≤ ∑ m ∈ range (⌊n*z^2⌋₊+1), C * (1 / √(m+1:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hi (fun m _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      refine (inv_sqrt_sum _).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (add_le_add_left (Nat.floor_le (by positivity)) _)) (by norm_num)

private lemma low_scale (hz : Small z) (hg : 1 ≤ n*z^3) :
    √n * √(n*z^2+1) ≤ 2 * ((n:ℝ)^(2/3:ℝ)) * (n*z^3) := by
  have h₀ := hz.pos
  have h₁ : 1 ≤ n*z^2 := hg.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀.le (by linarith only [hz.small]) (by omega)) (Nat.cast_nonneg _))
  have h₂ : √n * √(n*z^2+1) ≤ 2 * (n*z) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n),
      show 0 ≤ (n:ℝ)^2*z^2 by positivity]
  refine h₂.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_pow_le_pow_left₀ (show 3 ≠ 0 by decide) (by positivity)
  rw [mul_pow, mul_pow ((n:ℝ)^(2/3:ℝ)), ← rpow_mul_natCast (Nat.cast_nonneg n),
    show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num, rpow_two]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (show 1 ≤ 3 by decide))
    (sq_nonneg (n:ℝ))]

lemma low_bound (hn : 0 < n) (hw : 0 < w) (hz : Small z) (hc : parameter z = n*w)
    (hg : 1 ≤ n*z^3) (B : ℕ) :
    (∑ m ∈ range B, if radius w m < 49*z/100 then strip n m w 0 else 0) ≤
      (6912000 * exp 3) * exp (-(n*z^3/8000)) := by
  have he : (n:ℝ)*z^3 ≤ 8000 * exp (n*z^3/8000) := by
    linarith only [add_one_le_exp (n*z^3/8000)]
  refine (low_sum hn hw hz hc B).trans ?_
  calc
    _ = (432 * exp 3 * exp (-(n*z^3/4000)) / ((n:ℝ)^(2/3:ℝ))) *
        (√n * √(n*z^2+1)) := by ring
    _ ≤ (432 * exp 3 * exp (-(n*z^3/4000)) / ((n:ℝ)^(2/3:ℝ))) *
        (2 * ((n:ℝ)^(2/3:ℝ)) * (8000 * exp (n*z^3/8000))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (low_scale hz hg).trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by
      rw [show -(n*z^3/8000) = -(n*z^3/4000) + n*z^3/8000 by ring,exp_add]
      field_simp
      ring

theorem low_remote (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop) :
    Tendsto (fun n => ∑ m ∈ range (n.choose 2+1),
      if radius (parameter (ζ n)/n) m < 49*ζ n/100
      then strip n m (parameter (ζ n)/n) 0 else 0) atTop (𝓝 0) := by
  have hh := (tendsto_exp_neg_atTop_nhds_zero.comp
    (hg.atTop_div_const (show (0:ℝ) < 8000 by norm_num))).const_mul (6912000 * exp 3)
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hζ,eventually_gt_atTop 0] with n hn hn₀
    have hp := parameter_pos hn
    apply sum_nonneg
    intro m _
    split
    · exact strip_nonneg (by positivity) _ _ _
    exact le_rfl
  filter_upwards [hζ,hz.eventually_lt_const (show (0:ℝ) < 1/10000 by norm_num),
    hg.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hn' hg' hn₀
  have hp := parameter_pos hn
  exact low_bound hn₀ (by positivity) ⟨hn,hn'.le⟩
    (mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)).symm hg' _

end

end CliqueSubdivisions.Forest
