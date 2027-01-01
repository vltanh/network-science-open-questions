module

public import CliqueSubdivisions.GrowingPowers

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

variable {n D : ℕ} {α β γ ε : ℝ}

lemma effort_ok (D B : ℕ) : 65536 * (max D B + 1)^4 ≤ effort D B :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

lemma targets_le (α : ℝ) (n : ℕ) : (targets α n:ℝ) ≤ (n:ℝ)^α :=
  Nat.floor_le (by positivity)

private lemma max_upper (D : ℕ) (hn : 0 < n) (ha : 0 < α) :
    ((max D (targets α n):ℕ):ℝ)+1 ≤ ((D:ℝ)+2)*(n:ℝ)^α := by
  have he := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) ha.le
  rw [Nat.cast_max]
  have hm : max (D:ℝ) (targets α n) ≤ D+(n:ℝ)^α :=
    max_le (le_add_of_nonneg_right (by positivity))
      ((targets_le α n).trans (le_add_of_nonneg_left (by positivity)))
  linarith only [he,hm,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D)]

private lemma size (D B : ℕ) :
    ((effort D B ^7+32+2*B*D:ℕ):ℝ) ≤ (65536^7+34)*(((max D B:ℕ):ℝ)+1)^84 := by
  let m : ℝ := (max D B:ℕ)+1
  have hu : 1 ≤ m := le_add_of_nonneg_left (by positivity)
  have hB : (B:ℝ) ≤ m := by unfold m; exact_mod_cast Nat.le_succ_of_le (le_max_right D B)
  have hD : (D:ℝ) ≤ m := by unfold m; exact_mod_cast Nat.le_succ_of_le (le_max_left D B)
  have hBD : (B:ℝ) * D ≤ m^84 := by
    refine le_trans ?_ (pow_le_pow_right₀ hu (show 2 ≤ 84 by decide))
    rw [sq]
    exact mul_le_mul hB hD (by positivity) (hu.trans' zero_le_one)
  unfold effort
  push_cast [-Nat.cast_max]
  rw [mul_pow,← pow_mul]
  change 65536^7*m^84+32+2*(B:ℝ)*D ≤ (65536^7+34)*m^84
  have hpow : 1 ≤ m^84 := one_le_pow₀ hu
  linarith only [hBD,hpow]

private lemma scale_eq (hn : 0 < n) :
    start D α n ^3/24 * baseScale D n = (n:ℝ)^exponent D (-α) 3 / 192 := by
  have hf := factor_pos hn D
  unfold start baseScale
  rw [← power_eq hn,show location D (-α) n = saddle D (-α) n * factorD D n / 2 by
    rw [tilt hn];ring]
  field_simp
  ring

private lemma large (h : Bounds D α) :
    ∀ᶠ n in atTop, ((effort D (targets α n)^7+32+2*(targets α n)*D : ℕ):ℝ) ≤
      start D α n ^3 / 24 * baseScale D n := by
  filter_upwards [eventually_gt_atTop 0,
      smaller h.lower_gap (192 * ((65536^7+34)*((D:ℝ)+2)^84))] with n hn he
  have hp : (0:ℝ) < n := by positivity
  rw [scale_eq hn]
  apply (size D (targets α n)).trans
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (max_upper D hn h.pos) 84) (by positivity)) ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 192)]
  rw [← mul_assoc,mul_comm _ (192:ℝ),← mul_assoc]
  simpa only [Nat.cast_ofNat,mul_comm α (84:ℝ)] using he

private lemma slope (h : Bounds D α) :
    ∀ᶠ n in atTop, 160*((D:ℝ)+1)*(27*finish D α n ^3) ≤
      start D α n ^2/8 * factorD D n := by
  filter_upwards [eventually_gt_atTop 0,smaller h.slope (4*160*((D:ℝ)+1)*27)] with n hn he
  have hp : (0:ℝ) < n := by positivity
  rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_mul_natCast hp.le] at he
  unfold start finish location factorD
  linarith only [he]

lemma wide (h : Bounds D α) :
    ∀ᶠ n in atTop, Wide n D (targets α n) (effort D (targets α n))
      (start D α n) (finish D α n) := by
  filter_upwards [large h, slope h] with n hl hs
  exact ⟨hl,hs⟩

private lemma error_eq {a c : ℝ} (D B : ℕ) (ha : 0 < a) :
    (B:ℝ)*(2*(2*c)*(16*(Arms.risk (max D B) (effort D B) *
      (((B*D*(D+1):ℕ):ℝ)*budget a c)))) =
    1296*(D:ℝ)*(D+1)*((B:ℝ)^2/(((max D B:ℕ):ℝ)+1)^6)*(c/a)^3 := by
  unfold Arms.risk effort budget
  push_cast [-Nat.cast_max]
  have hm : (0:ℝ) < (max D B:ℕ)+1 := by positivity
  field_simp
  ring

private lemma fraction_le {x : ℝ} (D B : ℕ) (hx : 0 < x)
    (hu : x ≤ (B:ℝ)+1) :
    (B:ℝ)^2/(((max D B:ℕ):ℝ)+1)^6 ≤ 1/x^4 := by
  let m : ℝ := (max D B:ℕ)+1
  have hb : (B:ℝ)+1 ≤ m :=
    add_le_add_left (by exact_mod_cast le_max_right D B) _
  have hp := hx.trans_le (hu.trans hb)
  apply (div_le_div_iff₀ (pow_pos hp 6) (pow_pos hx 4)).mpr
  rw [one_mul]
  refine (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg B) ((le_add_of_nonneg_right zero_le_one).trans hb) 2)
    (pow_le_pow_left₀ hx.le (hu.trans hb) 4) (by positivity) (by positivity)).trans ?_
  rw [←pow_add]

lemma error_rate (D : ℕ) (α : ℝ) (hn : 0 < n) :
    windowError D α n ≤
        1296*(D:ℝ)*(D+1)*(n:ℝ)^((3*α/2/D - -α/D)*((3:ℕ):ℝ) - α*((4:ℕ):ℝ)) := by
  have hp : (0:ℝ) < n := by positivity
  have ha : 0 < start D α n := location_pos hn _ _
  have hc : 0 < finish D α n := location_pos hn _ _
  have hf := fraction_le D (targets α n) (Real.rpow_pos_of_pos hp α)
    (Nat.lt_floor_add_one ((n:ℝ)^α)).le
  unfold windowError
  dsimp only
  rw [error_eq D _ ha]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)).trans ?_
  unfold start finish location
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0), Real.rpow_sub hp,
      Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hp.le, Real.rpow_sub hp]
  exact le_of_eq (by ring)

theorem error_limit {D : ℕ} {α : ℝ} (h : Bounds D α) :
    Tendsto (windowError D α) atTop (𝓝 0) := by
  have ht := (pow_vanish h.rate).const_mul (1296*(D:ℝ)*(D+1))
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ha : 0 < start D α n := location_pos hn _ _
    have hc : 0 < finish D α n := location_pos hn _ _
    have := budget_pos ha hc
    unfold windowError Arms.risk
    dsimp only
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact error_rate D α hn


end

end CliqueSubdivisions.GrowingPivot.Bracket
