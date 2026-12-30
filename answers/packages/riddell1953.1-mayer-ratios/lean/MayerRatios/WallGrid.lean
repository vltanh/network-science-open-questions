module

public import MayerRatios.WallCount

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {L : ℝ} {j : ℕ} {x t : ℝ}

def side (L : ℝ) := Real.sqrt 2 * L

def grid (j : ℕ) := ((j+1)^3+1)/2

lemma side_bounds (hL : 1 ≤ L) : L ≤ side L ∧ side L ≤ 2 * L ∧ 1 ≤ side L := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hh : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hu : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hl : (1:ℝ) ≤ L := by exact hL
  have h := le_mul_of_one_le_left (show (0:ℝ) ≤ L by positivity) hh
  exact ⟨h, mul_le_mul_of_nonneg_right hu (by positivity),hl.trans h⟩

lemma volume_eq (L : ℝ) : (side L)^3 = 2 * speed L := by
  rw [side,mul_pow,speed,closeDensity,pow_succ (Real.sqrt 2) 2,Real.sq_sqrt (by norm_num)]
  ring

lemma grid_bound (j : ℕ) :
    ((j:ℝ)+1)^3 ≤ 2*grid j ∧ 2*(grid j:ℝ) ≤ (j+1:ℝ)^3+1 := by
  have h := Nat.mod_lt ((j+1)^3+1) (by decide : 0 < 2)
  have he := Nat.mod_add_div ((j+1)^3+1) 2
  unfold grid
  constructor <;> exact_mod_cast (by omega)

lemma count_upper (hL : 1 ≤ L) (hj : (j:ℝ) ≤ side L) :
    (grid j:ℝ) / speed L ≤ 1 + 12 / L := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp := speed_pos hL
  obtain ⟨hl,_,hs⟩ := side_bounds hL
  have hu := pow_le_pow_left₀ (by positivity) (add_le_add_left hj 1) 3
  have hc : 2*(grid j:ℝ) ≤ (side L)^3 + 8*(side L)^2 := by
    nlinarith only [(grid_bound j).2,hu,hs,sq_nonneg (side L-1)]
  have hv : (grid j:ℝ) / speed L ≤ 1 + 12 / side L := by
    have h₀ : 0 < side L := by linarith
    rw [div_le_iff₀ hp,← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
      mul_left_comm (2:ℝ),← volume_eq]
    field_simp
    nlinarith only [hc,sq_nonneg (side L)]
  exact hv.trans (add_le_add_right (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) hl) _)

lemma count_lower (hL : 1 ≤ L) (j : ℕ) :
    3*((j:ℝ)+1-side L) ≤ ((grid j:ℝ) / speed L - 1)*side L := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs := speed_pos hL
  have hp : 0 < side L := by unfold side; positivity
  have hh : 2*(grid j:ℝ) - (side L)^3 ≥ 3*((j:ℝ)+1-side L)*(side L)^2 := by
    have he : 0 ≤ ((j:ℝ)+1-side L)^2 * ((j:ℝ)+1+2*side L) := by positivity
    linarith only [(grid_bound j).1,he]
  have hv : speed L = (side L)^3/2 := by linarith only [volume_eq L]
  rw [hv]
  field_simp
  linarith only [hh]

lemma inner (hL : 1 ≤ L) (ht : 0 < t) (h : side L = j+1+x) (hx : 0 ≤ x) :
    shortfall (speed L) t (grid j) ≤ 3*(t/L)*x := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hl := (side_bounds hL).1
  have hh := count_lower hL j
  have hv : 1 - (grid j:ℝ) / speed L ≤ 3*x/side L := by
    rw [le_div_iff₀ (by linarith)]
    linarith only [hh,h]
  rw [shortfall]
  refine le_trans (mul_le_mul_of_nonneg_left (hv.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)) ht.le) ?_
  exact le_of_eq (by ring)

lemma outer (hL : 1 ≤ L) (ht : 0 < t) (h : side L = j+x) (hx : x ≤ 1) :
    shortfall (speed L) t (grid j) ≤ -(t/L)*(1-x) := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hl := (side_bounds hL).2.1
  have hh := count_lower hL j
  have hv : (1-x)/L ≤ (grid j:ℝ) / speed L - 1 := by
    have h₀ : 0 < side L := by unfold side; positivity
    rw [← mul_le_mul_iff_left₀ h₀]
    refine le_trans (mul_le_mul_of_nonneg_left hl (div_nonneg (sub_nonneg.mpr hx) (by positivity))) ?_
    rw [div_mul_eq_mul_div,mul_left_comm,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (0:ℝ) < L).ne']
    linarith only [hh,h,hx]
  rw [shortfall]
  have hmul := mul_le_mul_of_nonneg_left hv ht.le
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at hmul
  linarith only [hmul]

end
end MayerRatios.Counts
