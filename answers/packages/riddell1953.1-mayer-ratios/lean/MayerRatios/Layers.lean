module

public import MayerRatios.Mass

/-! Quadratic errors and maximal basal offsets in a finite stack. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Encoding each quadratic error by one nonnegative integer gives
an explicit slack for each retained edge and a bound on the sum of labels. -/
theorem encode_errors {ι : Type*} (s : Finset ι) (d L : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (hd : ∀ e ∈ s, 0 ≤ d e) (hL : ∀ e ∈ s, -d e ≤ L e) :
    (∀ e ∈ s, 1 / k < 2 / k + (⌊k * d e⌋₊ : ℝ) / k + L e) ∧
    ∑ e ∈ s, (⌊k * d e⌋₊ : ℝ) ≤ k * ∑ e ∈ s, d e := by
  constructor
  · intro e he
    have h := Nat.lt_floor_add_one (k * d e)
    field_simp
    linarith [mul_le_mul_of_nonneg_left (hL e he) hk.le]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => Nat.floor_le (mul_nonneg hk.le (hd e he))

private theorem sub_variation {h i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ h - 3) (hij : i ≤ j)
    (a : ℕ → ℝ) :
    |a j - a i| ≤ ∑ l ∈ Finset.Ico 2 (h - 3), |a (l + 1) - a l| := by
  rw [← Finset.sum_Ico_sub a hij]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi hj)
    (fun _ _ _ => abs_nonneg _)

/-- A stack with four boundary layers. The maximal offset is close
to the full-stack mean if the variation on inner layers is small. -/
theorem layer_peak {h j : ℕ} {v V ε : ℝ} (a : ℕ → ℝ)
    (hh : 8 ≤ h) (hj : j < h) (hv : 0 ≤ v) (he : 0 ≤ ε)
    (ha : ∀ i < h, 0 ≤ a i)
    (strip : ∀ i < h, i < 2 ∨ h - 2 ≤ i → a i ≤ ε)
    (mean : ∑ i ∈ Finset.range h, a i = h * v)
    (variation : ∑ i ∈ Finset.Ico 2 (h - 3), |a (i + 1) - a i| ≤ V) :
    a j ≤ v + 8 * v / h + ε + V := by
  have hV : 0 ≤ V := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans variation
  have h₁ : (8 : ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (0 : ℝ) < h := by linarith
  by_cases hx : j < 2 ∨ h - 2 ≤ j
  · exact (strip j hj hx).trans (by
      have hp : 0 ≤ 8 * v / h := by positivity
      linarith)
  have hstep : ∀ i ∈ Finset.Ico 2 (h - 2), a j - V ≤ a i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rcases le_total i j with hle | hle
    · have hw := (sub_variation hi.1 (show j ≤ h - 3 by omega) hle a).trans variation
      linarith [(abs_le.mp hw).2]
    · have hw := (sub_variation (by omega) (show i ≤ h - 3 by omega) hle a).trans variation
      linarith [(abs_le.mp hw).1]
  have hs : (∑ _ ∈ Finset.Ico 2 (h - 2), (a j - V)) ≤ (h : ℝ) * v := by
    rw [← mean]
    refine (Finset.sum_le_sum hstep).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ h' =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp h').2 (Nat.sub_le h 2)))
      (fun i hi _ => ha i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.sub_sub,
    Nat.cast_sub (by omega)] at hs
  norm_num at hs
  have hd : (h : ℝ) / ((h : ℝ) - 4) ≤ 1 + 8 / (h : ℝ) := by
    field_simp [show (0 : ℝ) < h - 4 by linarith]
    linarith
  have ht := (le_div_iff₀ (by linarith : (0 : ℝ) < h - 4)).mpr
    (show (a j - V) * (h - 4) ≤ h * v by linarith)
  have hu := mul_le_mul_of_nonneg_right hd hv
  rw [div_mul_eq_mul_div, add_mul, div_mul_eq_mul_div] at hu
  linarith

end

end MayerRatios
