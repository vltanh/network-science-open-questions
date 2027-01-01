module

public import CliqueSubdivisions.ForestBorel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The truncated generating function for unrooted components is bounded
by integrating its logarithmic derivative at the forest parameter. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {w y z : ℝ}

/-- Truncated exponential generating function for the unrooted forest weights. -/
def series (n : ℕ) (w z : ℝ) := ∑ b ∈ range (n+1), freeTerm w z b

def slope (n : ℕ) (w z : ℝ) :=
  ∑ b ∈ range n, freeWeight w (1+b) 1 * z^b / b.factorial

lemma series_zero (n : ℕ) (w : ℝ) : series n w 0 = 1 := by
  rw [series,sum_eq_single_of_mem 0 (by simp)]
  · simp [freeTerm,freeWeight]
  intro i _ hi
  simp [freeTerm,zero_pow hi]

lemma series_nonneg (hw : 0 ≤ w) (hz : 0 ≤ z) (n : ℕ) : 0 ≤ series n w z :=
  sum_nonneg fun _ _ => freeTerm_nonneg hw hz _

lemma series_deriv (n : ℕ) (w z : ℝ) : HasDerivAt (series n w) (slope n w z) z := by
  let d (b : ℕ) := freeWeight w b 0 * (b*z^(b-1)) / b.factorial
  have h : (∑ b ∈ range (n+1), d b) = slope n w z := by
    rw [sum_range_succ',show d 0 = 0 by simp [d],add_zero]
    apply sum_congr rfl
    intro b _
    unfold d
    rw [free_mark,Nat.add_comm 1 b,Nat.add_sub_cancel,Nat.factorial_succ]
    push_cast
    field_simp
  rw [← h]
  exact HasDerivAt.fun_sum fun b _ =>
    (((hasDerivAt_pow b z).const_mul (freeWeight w b 0)).div_const (b.factorial:ℝ))

lemma slope_bound (hw : 0 < w) (hy : 0 ≤ y) (n : ℕ) :
    slope n w (arg w y) ≤ Real.exp y * series n w (arg w y) := by
  have hz : 0 ≤ arg w y := by unfold arg; positivity
  have he := series_nonneg hw.le hz n
  rw [slope]
  simp_rw [normalized_free hw 1, Nat.cast_one, one_mul]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [sum_range_diag_flip n (fun j t => borel 1 j y * freeTerm w (arg w y) t)]
  calc
    _ ≤ ∑ j ∈ range (n+1), borel 1 j y * series n w (arg w y) := by
      refine (sum_le_sum (g := fun j => borel 1 j y * series n w (arg w y))
        (fun j _ => ?_)).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.le_succ _)) (fun j _ _ => mul_nonneg (borel_nonneg hy _ _) he))
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => freeTerm_nonneg hw.le hz _)) (borel_nonneg hy _ _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left he (borel_sum hy 1 n)

def pure (w y : ℝ) := (y-y^2/2)/w

lemma arg_deriv (w y : ℝ) :
    HasDerivAt (arg w) ((1-y)*Real.exp (-y)/w) y := by
  have h := ((hasDerivAt_id' y).mul (hasDerivAt_id' y).neg.exp).div_const w
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

lemma pure_deriv (w y : ℝ) :
    HasDerivAt (pure w) ((1-y)/w) y := by
  have h := ((hasDerivAt_id' y).sub ((hasDerivAt_pow 2 y).div_const 2)).div_const w
  convert h using 1
  · rfl
  norm_num

lemma series_bound (hw : 0 < w) (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℕ) :
    series n w (arg w y) ≤ Real.exp (pure w y) := by
  let f (t : ℝ) := series n w (arg w t)*Real.exp (-pure w t)
  have h (t : ℝ) : HasDerivAt f
      ((slope n w (arg w t)*Real.exp (-t) - series n w (arg w t)) *
        (1-t)/w*Real.exp (-pure w t)) t := by
    have he := ((series_deriv n w (arg w t)).comp t (arg_deriv w t)).mul (pure_deriv w t).neg.exp
    convert he using 1
    · rfl
    simp only [Function.comp_apply,Pi.neg_apply]
    ring
  have ha : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨ht,ht'⟩ := interior_subset ht
    rw [(h t).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply div_nonpos_of_nonpos_of_nonneg _ hw.le
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr ht')
    rw [sub_nonpos,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos t),mul_comm]
    exact slope_bound hw ht n
  have he := ha (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show y ∈ Set.Icc 0 1 from ⟨hy,hy'⟩) hy
  have h₀ : f 0 = 1 := by
    unfold f
    rw [show arg w 0 = 0 by simp [arg],series_zero]
    simp [pure]
  rw [h₀] at he
  unfold f at he
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at he

/-- Exterior coefficient estimate for any common upper bound on Borel probabilities. -/
lemma rooted_bound (hw : 0 < w) (hy : 0 ≤ y) (hy' : y ≤ 1) (s b : ℕ)
    {R : ℝ} (hR : ∀ t, borel s t y ≤ R) :
    rootedWeight s b w * arg w y ^ b / b.factorial ≤
      Real.exp (s*y + pure w y) * R := by
  have hz : 0 ≤ arg w y := by unfold arg; positivity
  have hR' : 0 ≤ R := (borel_nonneg hy s 0).trans (hR 0)
  rw [normalized_rooted hw,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    _ ≤ ∑ t ∈ range (b+1), freeTerm w (arg w y) (b-t) * R := by
      exact sum_le_sum fun t _ => (mul_le_mul_of_nonneg_right (hR t)
        (freeTerm_nonneg hw.le hz _)).trans_eq (mul_comm _ _)
    _ = series b w (arg w y) * R := by
      rw [← sum_mul]
      exact congrArg (· * R) (sum_range_reflect (freeTerm w (arg w y)) (b+1))
    _ ≤ _ := mul_le_mul_of_nonneg_right (series_bound hw hy hy' b) hR'

lemma borel_one (hy : 0 ≤ y) (s t : ℕ) : borel s t y ≤ 1 :=
  (single_le_sum (f := fun j => borel s j y) (fun _ _ => borel_nonneg hy _ _)
    (mem_range.mpr (Nat.lt_succ_self t))).trans (borel_sum hy s t)

end

end CliqueSubdivisions.Forest
