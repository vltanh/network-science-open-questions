module

public import CliqueScores.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace CliqueScores

variable {p d : ℕ} {s R t : ℝ}

lemma rate_nonneg (p : ℕ) : 0 ≤ rate p := by
  unfold rate
  positivity

/-- The Newton factor stays in the unit interval. -/
theorem step_interval (hp : p ≠ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ step p t ∧ step p t ≤ 1 := by
  have h : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h₁ : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (pow_le_one₀ ht ht')
  have h₂ : 1 - t ^ p ≤ p * (1 - t) := by
    have hl := one_add_mul_le_pow (show -2 ≤ t - 1 by linarith) p
    rw [show 1 + (t - 1) = t by ring] at hl
    linarith
  unfold step
  constructor
  · positivity
  calc
    _ ≤ t * (1 + (p : ℝ)⁻¹ * (p * (1 - t))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left h₂ (by positivity)) _) ht
    _ = t * (2 - t) := by field_simp; ring
    _ ≤ 1 := by nlinarith [sq_nonneg (1 - t)]

private lemma ratio_step (hp : p ≠ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - step p t) * t ≤ rate p * step p t * (1 - t) := by
  have h : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h₁ := sub_nonneg.mpr (pow_le_of_le_one ht ht' hp)
  have h₂ := sub_nonneg.mpr (pow_le_one₀ (n := p) ht ht')
  rw [← sub_nonneg]
  calc
    (0 : ℝ) ≤ t * (p * (t - t ^ p) + t * (1 - t ^ p)) / (p * ((p : ℝ) + 1)) := by
      positivity
    _ = _ := by unfold rate step; field_simp; ring

lemma factor_interval (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    0 ≤ factor d R s k ∧ factor d R s k ≤ 1 := by
  induction k with
  | zero =>
    rw [factor, ← he.pow_abs, ← div_eq_mul_inv]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (abs_nonneg s) hs d)⟩
  | succ k ih =>
    rw [factor]
    exact step_interval (Nat.succ_ne_zero d) ih.1 ih.2

/-- A cross-multiplied relative error estimate valid even on the zero eigenspace. -/
theorem factor_contraction (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    factor d R s 0 * (1 - factor d R s k) ≤
      rate (d + 1) ^ k * factor d R s k := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    nlinarith [sq_nonneg (factor d R s 0)]
  | succ k ih =>
    obtain ⟨ht, ht'⟩ := factor_interval he hR hs k
    have h₀ := (factor_interval he hR hs 0).1
    have hρ := rate_nonneg (d + 1)
    rw [factor.eq_2, pow_succ]
    rcases ht.eq_or_lt with hz|hp
    · rw [← hz, sub_zero, mul_one] at ih
      simp [← hz, step] at ih ⊢
      exact ih
    have hm := (step_interval (Nat.succ_ne_zero d) ht ht').1
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = factor d R s 0 * ((1 - step (d + 1) (factor d R s k)) * factor d R s k) :=
        mul_assoc _ _ _
      _ ≤ factor d R s 0 * (rate (d + 1) * step (d + 1) (factor d R s k) *
          (1 - factor d R s k)) :=
        mul_le_mul_of_nonneg_left (ratio_step (Nat.succ_ne_zero d) ht ht') h₀
      _ = rate (d + 1) * step (d + 1) (factor d R s k) *
          (factor d R s 0 * (1 - factor d R s k)) := by ring
      _ ≤ rate (d + 1) * step (d + 1) (factor d R s k) *
          (rate (d + 1) ^ k * factor d R s k) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg hρ hm)
      _ = _ := by ring

/-- The absolute approximation does not require a positive lower spectral bound. -/
theorem scalar_error (hd : d ≠ 0) (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    |s * factor d R s k - s| ^ d ≤ R ^ d * rate (d + 1) ^ k := by
  have ht := factor_interval he hR hs k
  have hρ := rate_nonneg (d + 1)
  have hp : 0 ≤ 1 - factor d R s k := sub_nonneg.mpr ht.2
  rw [abs_sub_comm, show s - s * factor d R s k = s * (1 - factor d R s k) by ring,
    abs_mul, abs_of_nonneg hp, mul_pow]
  calc
    _ ≤ |s| ^ d * (1 - factor d R s k) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hp (by linarith [ht.1]) hd) (by positivity)
    _ = R ^ d * (factor d R s 0 * (1 - factor d R s k)) := by
      rw [he.pow_abs, factor]; field_simp
    _ ≤ R ^ d * (rate (d + 1) ^ k * factor d R s k) :=
      mul_le_mul_of_nonneg_left (factor_contraction he hR hs k) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) ht.2) (by positivity)

private lemma rate_power (hp : p ≠ 0) : rate p ^ p ≤ (2 : ℝ)⁻¹ := by
  have h : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hz : rate p = (1 + (p : ℝ)⁻¹)⁻¹ := by
    unfold rate
    field_simp
  rw [hz, inv_pow, ← one_div, ← one_div (2 : ℝ)]
  apply one_div_le_one_div_of_le (by positivity)
  have hb := one_add_mul_le_pow (show -2 ≤ (p : ℝ)⁻¹ by
    linarith [inv_pos.mpr h]) p
  rw [mul_inv_cancel₀ h.ne'] at hb
  linarith

/-- The explicit number of rounds supplies the uniform tolerance on q labels. -/
theorem budget {q : ℕ} (hq : q ≠ 0) (d : ℕ) :
    (q : ℝ) ^ d * rate (d + 1) ^ rounds q d ≤ ((2 * (q : ℝ))⁻¹) ^ d := by
  have h : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hρ := rate_nonneg (d + 1)
  let m := Nat.log 2 (2 * q * q) + 1
  have hl : 2 * (q : ℝ) * q < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (2 * q * q)
  rw [rounds, pow_mul, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (q : ℝ) * ((2 : ℝ)⁻¹) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (rate_power (Nat.succ_ne_zero d)) m) h.le
    _ ≤ _ := by rw [inv_pow]; field_simp; linarith

end CliqueScores
