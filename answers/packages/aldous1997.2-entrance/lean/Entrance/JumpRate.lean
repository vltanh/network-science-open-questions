module

public import Entrance.FixedScale
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The negative exponential transform of the compensated jump series. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private theorem exp_quadratic {z : ℝ} (hz : 0 ≤ z) :
    z - 1 + Real.exp (-z) ≤ z^2/2 := by
  let f (x : ℝ) := 1 - x + x*x/2 - Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f ((-1) + (1*x + x*1)/2 - Real.exp (-x)*(-1)) x := by
    have h := hasDerivAt_id' x
    exact ((h.const_sub 1).add ((h.mul h).div_const 2)).sub h.neg.exp
  have h : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) (by
      intro x
      rw [(hd x).deriv]
      linarith [Real.one_sub_le_exp_neg x])
  have hf := h hz
  simp [f] at hf
  linarith

private theorem jump_factor {u θ c : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hθ : 0 ≤ θ) :
    Real.exp (θ*u*c^2) * ((1 - Real.exp (-(u*c))) * Real.exp (-θ*c) + Real.exp (-(u*c))) ≤
      Real.exp (u*penalty c θ + u^2*θ/2*c^3) := by
  let A := 1 - Real.exp (-(θ*c))
  let B := 1 - Real.exp (-(u*c))
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp; positivity))
  have ha : A ≤ θ*c := by unfold A; linarith [Real.one_sub_le_exp_neg (θ*c)]
  have hb : u*c - (u*c)^2/2 ≤ B := by
    unfold B
    linarith [exp_quadratic (mul_nonneg hu hc)]
  have he : (1 - Real.exp (-(u*c))) * Real.exp (-θ*c) + Real.exp (-(u*c)) = 1 - A*B := by
    unfold A B
    rw [neg_mul]
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hf := mul_le_mul_of_nonneg_left hb hA
  have hg := mul_le_mul_of_nonneg_right ha (show 0 ≤ (u*c)^2/2 by positivity)
  unfold A B at hf
  unfold A at hg
  unfold penalty A B
  linarith

/-- Exponential bound for a finite family of compensated clocks. See `lem:jump-transform`. -/
theorem jumpTransform (I : Type) [Fintype I] (c : I → ℝ) (u θ : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u) (hθ : 0 ≤ θ) :
    Real.exp (θ*u * ∑ i, (c i)^2) * trial c u (-θ) ≤
      Real.exp (u * (∑ i, penalty (c i) θ) + u^2*θ/2 * ∑ i, (c i)^3) := by
  rw [mul_sum,Real.exp_sum,trial,← prod_mul_distrib,mul_sum,mul_sum,← sum_add_distrib,Real.exp_sum]
  exact prod_le_prod₀
    (fun i _ => mul_nonneg (Real.exp_pos _).le (factor_nonneg hu (hc i) _))
    (fun i _ => jump_factor (hc i) hu hθ)

theorem penalty_bounds {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) :
    0 ≤ penalty c θ ∧ penalty c θ ≤ θ^2/2 * c^3 := by
  unfold penalty
  constructor
  · exact mul_nonneg hc (by linarith [Real.one_sub_le_exp_neg (θ*c)])
  · linarith [mul_le_mul_of_nonneg_left (exp_quadratic (mul_nonneg hθ hc)) hc]

theorem penalty_summable {c : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3)) :
    Summable (fun i => penalty (c i) θ) :=
  Summable.of_nonneg_of_le (fun i => (penalty_bounds (hc i) hθ).1)
    (fun i => (penalty_bounds (hc i) hθ).2) (h3.mul_left (θ^2/2))

private theorem penalty_limit {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun θ : ℝ => penalty c θ / θ^2) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := c^2)).div_atTop (tendsto_id (α := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 0] with θ hθ
    exact div_nonneg (penalty_bounds hc hθ.le).1 (sq_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with θ hθ
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le hc))
  have h2 : penalty c θ ≤ θ*c^2 := by
    unfold penalty
    nlinarith
  exact (div_le_div_of_nonneg_right h2 (sq_nonneg θ)).trans_eq (by simp; field_simp)

/-- The compensated jump exponent is subquadratic under cubic summability. See `lem:subquadratic`. -/
theorem subquadratic (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3)) :
    Tendsto (fun θ : ℝ => jumpRate c θ / θ^2) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun θ : ℝ => fun i => penalty (c i) θ / θ^2) (g := fun _ => (0:ℝ))
    (h3.mul_left (1/2)) (fun i => penalty_limit (hc i)) (by
      filter_upwards [eventually_gt_atTop 0] with θ hθ i
      obtain ⟨h0,hb⟩ := penalty_bounds (hc i) hθ.le
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h0 (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      linarith)
  simpa only [tsum_div_const,tsum_zero,jumpRate] using ht

end Entrance
