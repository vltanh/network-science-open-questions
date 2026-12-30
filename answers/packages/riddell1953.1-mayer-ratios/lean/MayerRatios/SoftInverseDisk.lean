module

public import MayerRatios.SoftDefs
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace MayerRatios.Soft.Inverse

open Slit Metric
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s z w : ℂ} {b M δ N η R : ℝ} {U : Set ℂ}

/-- Uniform bounds on the parameter neighbourhood and the activity disk. -/
structure Bounds (b M δ N η : ℝ) (U : Set ℂ) : Prop where
  nonneg : 0 ≤ N
  room : N + 1 ≤ M
  half : η ≤ 1/2
  arg : ∀ s ∈ U, ‖s‖ ≤ M
  ne : ∀ s ∈ U, factor b s ≠ 0
  perturb : ∀ s ∈ U, M * δ * ‖(factor b s)⁻¹‖ ≤ η
  size : ∀ s ∈ U, ‖change b s‖ + 1 ≤ N

lemma parameters {D : Set ℂ} (hc : IsCompact D) (hn : ∀ s ∈ D, factor b s ≠ 0)
    (hu : U ⊆ D) (hR : 1 ≤ R) (he : 0 < η) (hh : η ≤ 1/2) :
    ∃ N : ℝ, R < N ∧ ∃ M : ℝ, R < M ∧ ∃ δ : ℝ, 0 < δ ∧ Bounds b M δ N η U := by
  have ha : ContinuousOn (factor b) D :=
    fun s _ => (analytic_factor b s).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (continuousOn_id.div ha hn)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (ha.inv₀ hn)
  let N := R + |B| + 2
  let M := N + 1 + |L|
  let δ := η / (M * (|C| + 1))
  have hN : R < N := by unfold N; linarith [abs_nonneg B]
  have hM : N + 1 ≤ M := le_add_of_nonneg_right (abs_nonneg L)
  have hMp : 0 < M := by linarith
  have hp : 0 < M * (|C| + 1) := by positivity
  have hd : 0 < δ := div_pos he hp
  refine ⟨N,hN,M,by linarith,δ,hd,by linarith,hM,hh,?_,fun s hs => hn s (hu hs),?_,?_⟩
  · intro s hs
    have h : ‖s‖ ≤ L := hL s (hu hs)
    exact h.trans ((le_abs_self L).trans (le_add_of_nonneg_left (by linarith)))
  · intro s hs
    have h : ‖(factor b s)⁻¹‖ ≤ C := hC s (hu hs)
    calc
      _ ≤ M * δ * (|C| + 1) := mul_le_mul_of_nonneg_left
        (h.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
        (mul_pos hMp hd).le
      _ = δ * (M * (|C| + 1)) := by ring
      _ = η := div_mul_cancel₀ _ hp.ne'
  intro s hs
  have h : ‖change b s‖ ≤ B := hB s (hu hs)
  unfold N
  linarith [le_abs_self B]

/-- The fixed point equation is the perturbed inverse equation. -/
def step (b : ℝ) (f : Space 1 → ℝ) (s z : ℂ) :=
  change b s + z * (1 - kernel f s z / factor b s)

lemma step_iff (hn : factor b s ≠ 0) : step b f s z = z ↔ s = z * kernel f s z := by
  rw [step,change,one_sub_div hn,mul_div_assoc',← add_div,div_eq_iff hn]
  constructor
  · intro h
    linear_combination h
  intro h
  linear_combination h

lemma Bounds.inner (h : Bounds b M δ N η U) : N ≤ M :=
  (le_add_of_nonneg_right zero_le_one).trans h.room

lemma Bounds.change_analytic (h : Bounds b M δ N η U) (hs : s ∈ U) :
    AnalyticAt ℂ (change b) s :=
  analyticAt_id.div (analytic_factor b s) (h.ne s hs)

lemma Bounds.step_analytic (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ M) : AnalyticAt ℂ (step b f s) z :=
  analyticAt_const.add (analyticAt_id.mul (analyticAt_const.sub
    ((hc.right s z (h.arg s hs) hz).div analyticAt_const (h.ne s hs))))

lemma Bounds.step_error (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ M) : ‖step b f s z - change b s‖ ≤ η := by
  rw [step,add_sub_cancel_left,one_sub_div (h.ne s hs),div_eq_mul_inv,
    ← mul_assoc,norm_mul,norm_mul,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hz (hc.close s z (h.arg s hs) hz)
    (norm_nonneg _) ((norm_nonneg _).trans hz)) (norm_nonneg _)).trans (h.perturb s hs)

lemma Bounds.step_bound (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ N) : ‖step b f s z‖ ≤ N := by
  have he := h.step_error hc hs (hz.trans h.inner)
  have hb := norm_le_norm_sub_add (step b f s z) (change b s)
  linarith only [he,hb,h.size s hs,h.half]

/-- A unit circle about a point of the activity disk lies in the larger disk. -/
lemma Bounds.deriv_bound (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ N) : ‖deriv (step b f s) z‖ ≤ 1/2 := by
  have hd : closedBall z 1 ⊆ closedBall (0:ℂ) M := by
    intro w hw
    have ht := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at ht
    exact mem_closedBall_zero_iff.mpr (by linarith only [ht,h.room,hz,mem_closedBall.mp hw])
  have ha : AnalyticOnNhd ℂ (fun w => step b f s w - change b s) (closedBall (0:ℂ) M) :=
    fun w hw => (h.step_analytic hc hs (mem_closedBall_zero_iff.mp hw)).sub analyticAt_const
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (ha.differentiableOn.diffContOnCl_ball hd) (C := η)
      (fun w hw => h.step_error hc hs
        (mem_closedBall_zero_iff.mp (hd (sphere_subset_closedBall hw))))
  rw [deriv_sub_const,div_one] at he
  exact he.trans h.half

lemma Bounds.contract (h : Bounds b M δ N η U) (hc : Control b M δ f)
    (hs : s ∈ U) (hz : ‖z‖ ≤ N) (hw : ‖w‖ ≤ N) :
    dist (step b f s z) (step b f s w) ≤ (1/2) * dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:ℂ) N).norm_image_sub_le_of_norm_deriv_le
    (fun t ht =>
      (h.step_analytic hc hs ((mem_closedBall_zero_iff.mp ht).trans h.inner)).differentiableAt)
    (fun t ht => h.deriv_bound hc hs (mem_closedBall_zero_iff.mp ht))
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)

end
end MayerRatios.Soft.Inverse
