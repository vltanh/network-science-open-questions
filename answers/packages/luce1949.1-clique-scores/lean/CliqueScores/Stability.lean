module

public import CliqueScores.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CliqueScores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {e R : ℝ} {Y Z Y' Z' : Matrix V V ℝ}

private lemma growth (hp : p ≠ 0) : (1 + 3 / (p : ℝ)) ^ p ≤ 27 := by
  have h : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  calc
    _ ≤ Real.exp (3 / p) ^ p := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp 3 := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ h.ne']
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9]) _
    _ = _ := by norm_num

omit [Nonempty V] in
private lemma product_difference (A B C D : Matrix V V ℝ) :
    ‖A * C - B * D‖ ≤ ‖A - B‖ * ‖C‖ + ‖B‖ * ‖C - D‖ := by
  have h : A * C - B * D = (A - B) * C + B * (C - D) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private lemma power_difference {c : ℝ} (hc : 1 ≤ c) (hY : ‖Y‖ ≤ c)
    (hZ : ‖Z‖ ≤ c) (k : ℕ) :
    ‖Y ^ k - Z ^ k‖ ≤ k * c ^ k * ‖Y - Z‖ := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ Z]
    refine (product_difference _ _ _ _).trans ?_
    have hn := (norm_pow_le Z k).trans (pow_le_pow_left₀ (norm_nonneg _) hZ k)
    calc
      _ ≤ (k * c ^ k * ‖Y - Z‖) * c + c ^ k * ‖Y - Z‖ :=
        add_le_add (mul_le_mul ih hY (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      _ ≤ (k * c ^ k * ‖Y - Z‖) * c + (c ^ k * ‖Y - Z‖) * c :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hc)
      _ = _ := by rw [pow_succ]; push_cast; ring

private lemma gain_bound (p : ℕ) (hz : ‖Z‖ ≤ 2) :
    ‖gain p Z‖ ≤ 1 + 3 / p := by
  unfold gain
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹)]
  have h : ‖(1 : Matrix V V ℝ) - Z‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

omit [Nonempty V] in
private lemma gain_difference (p : ℕ) (h : ‖Z' - Z‖ ≤ e) :
    ‖gain p Z' - gain p Z‖ ≤ (p : ℝ)⁻¹ * e := by
  rw [gain, gain, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹), norm_sub_rev Z]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- An update amplifies the joint error by at most 54 before the next rounding. -/
theorem update_bound (hp : p ≠ 0) (hR : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    (hY : ‖Y‖ ≤ R) (hZ : ‖Z‖ ≤ 1) (h₁ : ‖Y' - Y‖ ≤ R * e) (h₂ : ‖Z' - Z‖ ≤ e) :
    ‖Y' * gain p Z' - Y * gain p Z‖ ≤ R * (54 * e) ∧
    ‖Z' * gain p Z' ^ p - Z * gain p Z ^ p‖ ≤ 54 * e := by
  have h : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hl : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  let c := 1 + 3 / (p : ℝ)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc₀ := zero_le_one.trans hc
  have hu : c ≤ 4 := by
    have ht : 3 / (p : ℝ) ≤ 3 := (div_le_iff₀ h).mpr (by linarith)
    unfold c
    linarith
  have hZ' : ‖Z'‖ ≤ 2 := by
    have ht := norm_sub_norm_le Z' Z
    linarith
  have hj : ‖gain p Z‖ ≤ c := gain_bound p (by linarith)
  have hk : ‖gain p Z'‖ ≤ c := gain_bound p hZ'
  have hd := gain_difference p h₂
  have ha : ‖gain p Z' - gain p Z‖ ≤ e :=
    hd.trans (mul_le_of_le_one_left he (inv_le_one_of_one_le₀ hl))
  constructor
  · refine (product_difference _ _ _ _).trans ?_
    calc
      _ ≤ R * e * 4 + R * e :=
        add_le_add (mul_le_mul h₁ (hk.trans hu) (norm_nonneg _) (by positivity))
          (mul_le_mul hY ha (norm_nonneg _) hR)
      _ ≤ _ := by nlinarith [mul_nonneg hR he]
  · have hb : ‖gain p Z' ^ p - gain p Z ^ p‖ ≤ 27 * e := by
      refine (power_difference hc hk hj p).trans ?_
      calc
        _ ≤ p * c ^ p * ((p : ℝ)⁻¹ * e) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ = c ^ p * e := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (growth hp) he
    have ht : ‖gain p Z' ^ p‖ ≤ 27 :=
      (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hk p).trans (growth hp))
    refine (product_difference _ _ _ _).trans ?_
    calc
      _ ≤ e * 27 + 1 * (27 * e) :=
        add_le_add (mul_le_mul h₂ ht (norm_nonneg _) he)
          (mul_le_mul hZ hb (norm_nonneg _) zero_le_one)
      _ = _ := by ring

end CliqueScores
