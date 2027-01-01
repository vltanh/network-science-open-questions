module

public import CliqueSubdivisions.HistogramConditional
public import CliqueSubdivisions.HistogramAffinity

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {n R : ℕ} {α z ζ δ : ℝ}

lemma half_sum (R : ℕ) : (∑ i : Fin R, (1/2:ℝ)^i.val) ≤ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← sum_mul]
    linarith only [ih]

lemma geometric_sum {f : Fin R → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, f i ≤ C * (1/2:ℝ)^i.val) : (∑ i, f i) ≤ C*2 := by
  refine (sum_le_sum fun i _ => hf i).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (half_sum R) hc

lemma linear_bound (j : ℕ) : (j:ℝ)+2 ≤ 2 * 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, show 0 ≤ (j:ℝ) by positivity]

lemma exact_nonneg (n R : ℕ) (hζ : 0 < ζ) (i : Fin R) : 0 ≤ exactRates R n ζ i :=
  mul_nonneg (Nat.cast_nonneg _) (atom_nonneg hζ.le _)

lemma exact_bound (n : ℕ) (hζ : 0 < ζ) (i : Fin R) :
    exactRates R n ζ i ≤ n * ζ^4 * ζ^i.val := by
  unfold exactRates poissonAtom
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [show ζ^4 * ζ^i.val = ζ^(i.val+4) by rw [pow_add, mul_comm]]
  exact (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
    (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ.le)))

lemma reference_tilt (R n : ℕ) (ζ : ℝ) :
    exactRates R n ζ = tiltRates R (n * poissonAtom ζ 2) ζ := by
  funext i
  unfold exactRates tiltRates poissonAtom coeff
  rw [show i.val+4=i.val+2+2 by omega, pow_add ζ (i.val+2)]
  norm_num
  ring

private lemma relative_power {b : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (hζ : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hbase : |α-b| ≤ δ*b) (htilt : |z-ζ| ≤ δ*ζ)
    (j : ℕ) : |α*z^j-b*ζ^j| ≤ 4^j * δ * (b*ζ^j) := by
  have hz' : z ≤ 2*ζ := by
    linarith only [(abs_le.mp htilt).2, mul_le_mul_of_nonneg_right hδ' hζ.le]
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    have h₁ := mul_le_mul ih hz' hz.le (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left htilt (show 0 ≤ b*ζ^j by positivity)
    have h₃ : 2 * (4:ℝ)^j + 1 ≤ 4^(j+1) := by
      rw [pow_succ]
      linarith only [show 1 ≤ (4:ℝ)^j from one_le_pow₀ (by norm_num)]
    rw [show α*z^(j+1)-b*ζ^(j+1) = (α*z^j-b*ζ^j)*z+b*ζ^j*(z-ζ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hz, abs_of_nonneg (show 0 ≤ b*ζ^j by positivity)]
    refine (add_le_add h₁ h₂).trans ?_
    convert mul_le_mul_of_nonneg_right h₃ (show 0 ≤ δ * (b*ζ^(j+1)) by positivity) using 1 <;> ring

lemma rate_error (R : ℕ) (hz : 0 < z) (hζ : 0 < ζ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) (i : Fin R) :
    |tiltRates R α z i - exactRates R n ζ i| ≤
      4^(i.val+2) * δ * exactRates R n ζ i := by
  have hb : 0 ≤ (n:ℝ) * poissonAtom ζ 2 := mul_nonneg (Nat.cast_nonneg _) (atom_nonneg hζ.le _)
  have hc : 0 ≤ coeff (i.val+2) := by unfold coeff; positivity
  have h := mul_le_mul_of_nonneg_right
    (relative_power hb hz hζ hδ hδ' hbase htilt (i.val+2)) hc
  rw [← abs_of_nonneg hc, ← abs_mul] at h
  rw [abs_of_nonneg hc] at h
  rw [reference_tilt]
  unfold tiltRates
  convert h using 1
  · congr 1; ring
  · ring

private lemma root_bound {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a-b| ≤ r*b) : (Real.sqrt a - Real.sqrt b)^2 ≤ r^2 * b := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    simp at h
    simp [h]
  have h₁ : |Real.sqrt a - Real.sqrt b| ≤ r * Real.sqrt b := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    calc
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = |a-b| := by
        rw [← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity), ← abs_mul]
        congr 1
        nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ ≤ _ := by rw [mul_assoc, ← sq, Real.sq_sqrt hb]; exact h
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hb] at h₂
  exact h₂

lemma square_error (R : ℕ) (hα : 0 < α) (hz : 0 < z) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) (i : Fin R) :
    (Real.sqrt (tiltRates R α z i) - Real.sqrt (exactRates R n ζ i))^2 ≤
      (256 * n * ζ^4 * δ^2) * (1/2:ℝ)^i.val := by
  refine (root_bound (tilt_nonneg R hα hz i) (exact_nonneg n R hζ i)
    (rate_error R hz hζ hδ hδ' hbase htilt i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (exact_bound n hζ i) (sq_nonneg _)).trans ?_
  have h := pow_le_pow_left₀ (show 0 ≤ 16*ζ by positivity)
    (show 16*ζ ≤ 1/2 by linarith only [hζ']) i.val
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i.val, pow_mul]
  ring

end Histogram

theorem rate_comparison (n R : ℕ) (α z ζ δ : ℝ) (hα : 0 < α) (hz : 0 < z)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) :
    (∑ i, (Real.sqrt (tiltRates R α z i) - Real.sqrt (exactRates R n ζ i))^2) ≤
      512 * n * ζ^4 * δ^2 := by
  have h := Histogram.geometric_sum (by positivity)
    (Histogram.square_error R hα hz hζ hζ' hδ hδ' hbase htilt)
  exact h.trans_eq (by ring)

end

end CliqueSubdivisions
