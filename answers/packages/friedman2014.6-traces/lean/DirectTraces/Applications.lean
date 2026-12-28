module

public import DirectTraces.Interpolation

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

/-- Dyadic summation at order r. See `lem:geometric`. -/
theorem geometric (A M : ℝ) (r : ℕ) (f : ℕ → ℝ) (_ha : 0 ≤ A) (_hm : 0 ≤ M)
    (hf : ∀ j : ℕ, |f j| ≤ A * (M*2^j)^(3*r) * (1/2:ℝ)^(j*(3*r+1))) :
    Summable f ∧ |∑' j, f j| ≤ 2*A*M^(3*r) := by
  have hgeom := (hasSum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (A*M^(3*r))
  have h : ∀ j : ℕ, ‖f j‖ ≤ A*M^(3*r) * (1/2:ℝ)^j := by
    intro j
    rw [Real.norm_eq_abs]
    apply (hf j).trans
    rw [mul_pow, ← pow_mul, Nat.mul_add j, mul_one j, pow_add,
      ← mul_assoc, ← mul_assoc, mul_assoc (A * _)]
    rw [← mul_pow]
    norm_num
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (f j)) h hgeom.summable
  refine ⟨Summable.of_norm_bounded hgeom.summable h, ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum h hgeom.summable).trans
  rw [hgeom.tsum_eq]
  exact le_of_eq (by ring)

/-- Fixed half-edges cannot occur in a leading reduced cycle. See `lem:cycle`. -/
theorem cycle (v e f : ℕ) (hd : 2*v ≤ 2*e+f) (hs : e+f ≤ v) :
    e = v ∧ f = 0 := by
  omega

/-- Paired segment sums by Cauchy and Schwarz. See `lem:pair`. -/
theorem paired {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a b : ι → ℝ) (c d w : κ → ℝ) (M : ℝ)
    (hw : ∀ j ∈ J, |w j| ≤ M) :
    (∑ i ∈ I, ∑ j ∈ J, a i * b i * (c j * (d j * w j)))^2 ≤
      ((∑ i ∈ I, a i^2) * ∑ i ∈ I, b i^2) *
      ((∑ j ∈ J, c j^2) * (∑ j ∈ J, d j^2) * M^2) := by
  have h₁ := sum_mul_sq_le_sq_mul_sq I a b
  have h₂ := sum_mul_sq_le_sq_mul_sq J c (fun j => d j * w j)
  have h₃ : (∑ j ∈ J, (d j * w j)^2) ≤ (∑ j ∈ J, (d j)^2) * M^2 := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hw j hj).trans (le_abs_self _))) (sq_nonneg _)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃
    (sum_nonneg (fun _ _ => sq_nonneg _)))
  simp_rw [← mul_sum]
  rw [← sum_mul, mul_pow, mul_assoc (∑ j ∈ J, c j ^ 2)]
  exact mul_le_mul h₁ h₄ (sq_nonneg _) (by positivity)

/-- Detection from common trace coefficients. See `lem:detect`. -/
theorem detection {ι : Type} (I E : Finset ι) (p a b : ι → ℝ)
    (n k D : ℕ) (C : ℝ) (hn : 0 < n) (hd : 0 < D) (hs : E ⊆ I)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hpos : ∀ i ∈ I, a i ≤ b i)
    (he : ∀ i ∈ E, 1 ≤ (D:ℝ) * n * (b i - a i))
    (hm : Matched n k C (∑ i ∈ I, p i * a i) (∑ i ∈ I, p i * b i)) :
    ∑ i ∈ E, p i ≤ 2 * C * D * (k:ℝ)^6 / n := by
  obtain ⟨m, h₁, h₂⟩ := hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD : 0 < (D:ℝ) := by exact_mod_cast hd
  have hf : ∀ i ∈ I, 0 ≤ p i * (b i - a i) :=
    fun i hi => mul_nonneg (hp i hi) (sub_nonneg.mpr (hpos i hi))
  calc
    _ ≤ ∑ i ∈ E, (D:ℝ)*n * (p i*(b i-a i)) := by
      apply sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (he i hi) (hp i (hs hi))
      linarith
    _ ≤ ∑ i ∈ I, (D:ℝ)*n * (p i*(b i-a i)) :=
      sum_le_sum_of_subset_of_nonneg hs
        (fun i hi _ => mul_nonneg (by positivity) (hf i hi))
    _ = (D:ℝ) * n * ((∑ i ∈ I, p i * b i) - ∑ i ∈ I, p i * a i) := by
      rw [← mul_sum]
      simp_rw [mul_sub, sum_sub_distrib]
      rw [mul_sub]
    _ ≤ (D:ℝ) * n * (2 * (C * (k:ℝ)^6 / n^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
    _ = _ := by
      field_simp

/-- A uniform inverse-sheet estimate implies convergence. See `cor:limit`. -/
theorem probability (C : ℝ) (p : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ p n)
    (hp : ∀ n : ℕ, 0 < n → p n ≤ C / n) :
    Tendsto p atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C) (Eventually.of_forall h₀)
  exact (eventually_gt_atTop (0:ℕ)).mono hp

end DirectTraces
