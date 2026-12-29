module

public import LabelEntropy.Sliding

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelEntropy

variable {V : Type}

/-- Control a clipped scale by a geometric majorant. See `lem:scale`. -/
theorem scaleBound (N L R : ℝ) (j : ℕ) (hL : 0 < L) (hR : 0 ≤ R)
    (hk : width L j ≤ N) :
    4 * L * Real.sqrt (N * (4 * width L j + 4 * R)) + 8 * width L j * L ≤
      16 * width L j * Real.sqrt (N * (L + R)) * (3 / 4 : ℝ) ^ j := by
  let k := width L j
  let q := (3 / 4 : ℝ) ^ j
  have hq : 0 ≤ q := by unfold q; positivity
  have hlk : L ≤ k := le_mul_of_one_le_right hL.le (one_le_pow₀ (by norm_num))
  have hkn : k ≤ N := hk
  have hkp := hL.trans_le hlk
  have hn := hkp.trans_le hkn
  have hr : L ≤ k * q ^ 2 := by
    unfold k width q
    rw [mul_assoc, ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    exact le_mul_of_one_le_right hL.le (one_le_pow₀ (by norm_num))
  have hmain : L ^ 2 * (k + R) ≤ k ^ 2 * (L + R) * q ^ 2 := by
    have h₁ : L * (k + R) ≤ k * (L + R) := by nlinarith
    nlinarith [mul_le_mul hr h₁ (by positivity) (by positivity)]
  let B := Real.sqrt (N * (L + R))
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hbs : B ^ 2 = N * (L + R) := Real.sq_sqrt (by positivity)
  have hf : L * Real.sqrt (N * (4 * k + 4 * R)) ≤ 2 * k * B * q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow (2 * k), hbs]
    nlinarith [mul_le_mul_of_nonneg_left hmain hn.le]
  have he : k * L ≤ k * B * q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow (k * B), mul_pow, hbs]
    have h : k ≤ N := hkn
    have h' : k ≤ k + R := by linarith
    have h'' : k ^ 2 ≤ N * (k + R) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hmain hn.le,
      mul_le_mul_of_nonneg_left h'' (sq_nonneg L)]
  change 4 * L * Real.sqrt (N * (4 * k + 4 * R)) + 8 * k * L ≤ 16 * k * B * q
  linarith

private theorem doubling {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ → I → E) (σ : ℕ → Equiv.Perm I) (L : ℝ) (j : ℕ) (hL : 0 < L) :
    discrepancy s σ j = (2 * width L j) • (pooled s L j - pooled s L (j+1)) := by
  have hk : 0 < width L j := by unfold width; positivity
  have hw : width L (j+1) = 2 * width L j := by unfold width; rw [pow_succ]; ring
  unfold discrepancy pooled
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp (σ j), hw, smul_sub, smul_smul,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul, mul_assoc, mul_inv_cancel₀ hk.ne',
    mul_one, two_smul]

/-- Bound a centered score by the pooled scores and their successive discrepancies. See `thm:dyadic`. -/
theorem dyadic {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ → I → E) (σ : ℕ → Equiv.Perm I) (N L R : ℝ) (J : ℕ) (u : E)
    (hL : 0 < L) (hR : 0 ≤ R) (hn : 0 < N)
    (hbase : ‖pooled s L 0‖ ≤ 16 * Real.sqrt (N * (L + R)))
    (hend : ‖u - pooled s L J‖ ≤ 4 * Real.sqrt (N * (L + R)))
    (hwidth : ∀ j < J, width L j ≤ N)
    (hdef : ∀ j < J, ‖discrepancy s σ j‖ ≤
      4 * L * Real.sqrt (N * (4 * width L j + 4 * R)) + 8 * width L j * L) :
    ‖u‖ ≤ 52 * Real.sqrt (N * (L + R)) := by
  let B := Real.sqrt (N * (L + R))
  have hb : 0 < B := by unfold B; positivity
  have step (j : ℕ) (hj : j < J) :
      ‖pooled s L j - pooled s L (j+1)‖ ≤ 8 * B * (3 / 4 : ℝ) ^ j := by
    have h := (hdef j hj).trans (scaleBound N L R j hL hR (hwidth j hj))
    have hk : 0 < 2 * width L j := by unfold width; positivity
    rw [doubling s σ L j hL, norm_smul, Real.norm_eq_abs, abs_of_pos hk] at h
    apply (mul_le_mul_iff_right₀ hk).mp
    unfold B
    linarith
  have bound (j : ℕ) (hj : j ≤ J) :
      ‖pooled s L j‖ ≤ 48 * B - 32 * B * (3 / 4 : ℝ) ^ j := by
    induction j with
    | zero =>
      rw [pow_zero]
      unfold B
      linarith
    | succ j ih =>
      have h := norm_le_norm_add_norm_sub (pooled s L j) (pooled s L (j+1))
      rw [pow_succ]
      linarith [ih (Nat.le_of_succ_le hj), step j hj]
  have h := norm_sub_norm_le u (pooled s L J)
  change ‖u‖ ≤ 52 * B
  change ‖u - pooled s L J‖ ≤ 4 * B at hend
  linarith [bound J le_rfl, show 0 ≤ B * (3 / 4 : ℝ) ^ J by positivity]

end LabelEntropy
