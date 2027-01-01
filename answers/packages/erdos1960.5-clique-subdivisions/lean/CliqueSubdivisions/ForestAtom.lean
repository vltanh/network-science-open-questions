module

public import CliqueSubdivisions.ForestAggregate

/-! Point probabilities for the Poisson law via Stirling bounds and
exponential tilting. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {k : ℕ} {l h : ℝ}

lemma atom_one (hl : 0 ≤ l) (k : ℕ) : poissonAtom l k ≤ 1 :=
  ((Histogram.atom_sum _).summable.le_tsum k (fun j _ => Histogram.atom_nonneg hl j)).trans_eq
    (Histogram.atom_sum _).tsum_eq

private lemma atom_stirling (hl : 0 ≤ l) (hk : 0 < k) :
    poissonAtom l k * √k ≤ 1 := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hh : l ≤ k * exp (l/k-1) := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (l/k-1)) hk'.le
    rw [sub_add_cancel,mul_div_cancel₀ _ hk'.ne'] at he
    exact he
  have h : exp (-l) * l^k ≤ (k:ℝ)^k * exp (-k) := by
    calc
      _ ≤ exp (-l) * ((k:ℝ)*exp (l/k-1))^k := by gcongr
      _ = _ := by
        rw [mul_pow,← exp_natCast_mul,mul_left_comm,← exp_add,
          show -l+k*(l/k-1) = -(k:ℝ) by field_simp;ring]
  rw [poissonAtom,div_mul_eq_mul_div,div_le_one (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans
    ((by ring : (k:ℝ)^k * exp (-k) * √k = √k*(k:ℝ)^k*exp (-k)).le.trans (factorial_lower _))

lemma atom_upper (hl : 0 < l) (k : ℕ) :
    poissonAtom l k * √l ≤ 2 := by
  by_cases he : l ≤ 2
  · have hs : √l ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by linarith only [he])
    exact (mul_le_of_le_one_left (sqrt_nonneg _) (atom_one hl.le k)).trans hs
  have hm : l ≤ 4*⌊l⌋₊ := by linarith only [he,Nat.lt_floor_add_one l]
  have hn : 0 < ⌊l⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hs : √l ≤ 2*√⌊l⌋₊ := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith
  have hr : poissonAtom l k ≤ poissonAtom l ⌊l⌋₊ :=
    (div_le_one (Histogram.atom_pos hl _)).mp (Histogram.ratio_bounds hl _).1
  refine (mul_le_mul hr hs (sqrt_nonneg _) (Histogram.atom_nonneg hl.le _)).trans ?_
  linarith only [atom_stirling hl.le hn]

lemma exp_box (hh : |h| ≤ 1) : 1/3 ≤ exp h ∧ exp h ≤ 3 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have he := (exp_le_exp.mpr (show -h ≤ 1 by linarith)).trans exp_one_lt_three.le
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at he
  exact ⟨by linarith only [he],(exp_le_exp.mpr hu).trans exp_one_lt_three.le⟩

lemma atom_tilt (hl : 0 < l) (hh : |h| ≤ 1) (k : ℕ) :
    poissonAtom l k * √l ≤ 4*exp (l*(h+h^2)-h*k) := by
  have hu : l*(exp h-1)-h*k ≤ l*(h+h^2)-h*k := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hh)).2
    exact (sub_le_sub_iff_right _).mpr (mul_le_mul_of_nonneg_left (by linarith only [he]) hl.le)
  have hi : poissonAtom l k =
      exp (l*(exp h-1)-h*k)*poissonAtom (l*exp h) k := by
    rw [poissonAtom,poissonAtom,mul_pow,← exp_natCast_mul]
    rw [show l*(exp h-1)-h*k = -l - (-(l*exp h)) - k*h by ring, exp_sub,exp_sub]
    field_simp
  have hs : √l ≤ 2*√(l*exp h) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left (exp_box hh).1 hl.le]
  rw [hi,mul_assoc]
  refine (mul_le_mul (exp_le_exp.mpr hu)
    (mul_le_mul_of_nonneg_left hs (Histogram.atom_nonneg (by positivity) _))
      (mul_nonneg (Histogram.atom_nonneg (by positivity) _) (sqrt_nonneg _)) (exp_pos _).le).trans ?_
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by linarith only [atom_upper (show 0 < l*exp h by positivity) k])
    (exp_pos _).le

lemma exp_two (hl : 0 ≤ l) : exp (-l)*l^2 ≤ 2 := by
  have hh := Real.sum_le_exp_of_nonneg hl 3
  norm_num [sum_range_succ] at hh
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith

lemma atom_far (hl : 0 < l) {k : ℕ} (hk : ¬(l/2 ≤ k ∧ (k:ℝ) ≤ 2*l)) :
    poissonAtom l k * √l * l^2 ≤ 2048 := by
  have hb : poissonAtom l k * √l ≤ 4*exp (-(l/16)) := by
    by_cases hk' : l/2 ≤ k
    · have hl' := not_le.mp (fun h => hk ⟨hk',h⟩)
      exact (atom_tilt hl (show |(1:ℝ)/4| ≤ 1 by norm_num) k).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hl',hl])) (by norm_num))
    exact (atom_tilt hl (show |(-1:ℝ)/4| ≤ 1 by norm_num) k).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hk'])) (by norm_num))
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg l)).trans
    (by linarith only [exp_two (show 0 ≤ l/16 by positivity)])

lemma atom_lower_tail {K s : ℝ} (hs : 0 < s) (hs' : s ≤ K)
    (hl : 0 < l) (hl' : l ≤ K) {k : ℕ} (hk : s/2 ≤ l-k) :
    poissonAtom l k * √l * s^4 ≤ 2048*K^2 := by
  have hK := hs.trans_le hs'
  have hh : |-(s/(4*K))| ≤ 1 := by
    rw [abs_neg,abs_of_pos (by positivity),div_le_one (by positivity)]
    linarith only [hs',hK]
  have hb : poissonAtom l k * √l ≤ 4*exp (-(s^2/(16*K))) := by
    refine (atom_tilt hl hh k).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl' hs.le,
      mul_le_mul_of_nonneg_left hk hK.le]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ s^4)).trans ?_
  have he := exp_two (show 0 ≤ s^2/(16*K) by positivity)
  field_simp at he
  linarith only [he]

end

end CliqueSubdivisions.Forest
