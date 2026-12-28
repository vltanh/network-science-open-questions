module

public import DirectTraces.Interpolation
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

open Metric

private theorem tailBound (c : ℕ → ℂ) (z v : ℂ) (A B : ℝ) (r : ℕ)
    (ha : 0 ≤ A) (hb : 0 < B) (hz : ‖z‖ * B ≤ 1/2)
    (hc : ∀ j, ‖c j‖ ≤ A * B^j) (hs : HasSum (fun j => c j * z^j) v) :
    ‖v - ∑ j ∈ range r, c j * z^j‖ ≤ 2*A * (‖z‖ * B)^r := by
  let t := ‖z‖ * B
  have ht : 0 ≤ t := mul_nonneg (norm_nonneg _) hb.le
  have hgeom := (hasSum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (A*t^r)
  have hc' (j : ℕ) : ‖c (j+r) * z^(j+r)‖ ≤ A*t^r * (1/2)^j := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (A * B^(j+r)) * ‖z‖^(j+r) := mul_le_mul_of_nonneg_right (hc _) (by positivity)
      _ = A*t^r * t^j := by
        unfold t
        rw [mul_assoc, ← mul_pow, mul_comm B, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hz j) (by positivity)
  have hs' := ((summable_nat_add_iff r).mpr hs.summable).norm
  have he := hs.summable.sum_add_tsum_nat_add r
  rw [hs.tsum_eq, add_comm, ← eq_sub_iff_add_eq] at he
  rw [← he]
  apply (norm_tsum_le_tsum_norm hs').trans
  apply (hs'.tsum_le_tsum hc' hgeom.summable).trans
  rw [hgeom.tsum_eq]
  exact le_of_eq (by unfold t; ring)

private theorem cauchy (f : ℂ → ℂ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 < B)
    (hd : DifferentiableOn ℂ f (closedBall 0 B⁻¹))
    (hf : ∀ z ∈ closedBall (0:ℂ) B⁻¹, ‖f z‖ ≤ A) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ A * B^j) ∧
      ∀ (r : ℕ) (z : ℂ), ‖z‖ * B ≤ 1/2 →
      ‖f z - ∑ j ∈ range r, c j * z^j‖ ≤ 2*A*(‖z‖*B)^r := by
  let c := fun j : ℕ => (j.factorial:ℂ)⁻¹ * iteratedDeriv j f 0
  have hc : ∀ j, ‖c j‖ ≤ A * B^j := by
    intro j
    have hj : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (inv_pos.mpr hb) (hd.mono closure_ball_subset_closedBall).diffContOnCl
      (fun z hz => hf z (sphere_subset_closedBall hz))
    unfold c
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    exact le_of_eq (by rw [inv_pow, div_inv_eq_mul]; field_simp)
  refine ⟨c, hc, ?_⟩
  intro r z hz
  have hz' : z ∈ ball (0:ℂ) B⁻¹ := by
    rw [mem_ball_iff_norm, sub_zero, ← one_div, lt_div_iff₀ hb]
    linarith
  apply tailBound c z (f z) A B r ha hb hz hc
  have h := Complex.hasSum_taylorSeries_on_ball (hd.mono ball_subset_closedBall) hz'
  convert h using 1
  ext j
  simp [c, smul_eq_mul, mul_left_comm, mul_comm]

/-- Coefficients and the all-order remainder on the inner disk. See `thm:series`. -/
theorem series (d b : ℕ) (P : Polynomial ℂ) (M : ℝ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hd : 0 < d) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (ha : ∑ j ∈ I, ‖a j‖ ≤ 36*(d:ℝ)^3) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ 6 * Real.exp 1 * M * (72*(d:ℝ)^3)^j) ∧
      ∀ (r : ℕ) (z : ℂ), ‖z‖ * (72*(d:ℝ)^3) ≤ 1/2 →
      ‖P.eval z / (∏ j ∈ I, (1 - a j * z)) - ∑ j ∈ range r, c j * z^j‖ ≤
        12 * Real.exp 1 * M * (‖z‖ * (72*(d:ℝ)^3))^r := by
  let B : ℝ := 72*(d:ℝ)^3
  let g := fun z => ∏ j ∈ I, (1 - a j * z)
  have hM : 0 ≤ M := (norm_nonneg _).trans h₀
  have hB : 0 < B := by unfold B; positivity
  have hf (z : ℂ) (hz : z ∈ closedBall (0:ℂ) B⁻¹) :
      1/2 ≤ ‖g z‖ ∧ ‖P.eval z / g z‖ ≤ 6 * Real.exp 1 * M := by
    rw [mem_closedBall_iff_norm, sub_zero, ← one_div, le_div_iff₀ hB] at hz
    apply rational d b P M z I a hb hp h₀ hs hz
    simp_rw [norm_mul, ← sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right ha (norm_nonneg z))
    unfold B at hz
    linarith
  have hg : Differentiable ℂ g := by
    unfold g
    exact Differentiable.fun_finsetProd fun i _ =>
      differentiable_const 1 |>.sub ((differentiable_const (a i)).mul differentiable_id)
  have hd' : DifferentiableOn ℂ (fun z => P.eval z / g z) (closedBall 0 B⁻¹) := by
    apply P.differentiable.differentiableOn.div hg.differentiableOn
    intro z hz
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (by norm_num) (hf z hz).1
  obtain ⟨c,hc,ht⟩ := cauchy _ (6 * Real.exp 1 * M) B (by positivity) hB hd'
    (fun z hz => (hf z hz).2)
  refine ⟨c, hc, ?_⟩
  intro r z hz
  apply (ht r z hz).trans
  unfold B
  exact le_of_eq (by ring)

end DirectTraces
