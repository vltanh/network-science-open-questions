module

public import Entrance.Marking

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Marking

variable {s L : ℝ} {f : ℝ → ℝ}

private theorem squares (z : MassSpace) : Summable (fun i => |z i|^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
    (lp.memℓp z).summable (show 0 < (2:ENNReal).toReal by norm_num)

private theorem finite_norm (z : MassSpace) (S : Finset ℕ) :
    Real.sqrt (∑ i ∈ S, |z i| ^ 2) ≤ ‖z‖ := by
  have hn : ‖z‖^2 = ∑' i, |z i|^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
      lp.norm_rpow_eq_tsum (show 0 < (2:ENNReal).toReal by norm_num) z
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
    ((squares z).sum_le_tsum S fun i _ => sq_nonneg _).trans hn.ge⟩

private theorem pairing (z w : MassSpace) (S : Finset ℕ) :
    ∑ i ∈ S, |z i| * |w i| ≤ ‖z‖ * ‖w‖ := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt S (fun i => |z i|) (fun i => |w i|)).trans
  exact mul_le_mul (finite_norm z S) (finite_norm w S) (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem variation (z w : MassSpace) (S : Finset ℕ) :
    ∑ i ∈ S, |(|z i| - |w i|)| * (|z i|+|w i|) ≤ ‖z-w‖ * (‖z‖+‖w‖) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (pairing (z-w) z S) (pairing (z-w) w S))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add, lp.coeFn_sub, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem limit (hs : 0 < s) (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) (z : MassSpace) :
    Tendsto (fun m => finiteMark s f (fun i => |z i|) (range m)) atTop (𝓝 (markKernel s f z)) := by
  let x := fun i => |z i|
  let h := fun m => finiteMark s f x (range m)
  have hstep : ∀ m, dist (h m) (h m.succ) ≤ s * L * |z m|^2 := by
    intro m
    have hz : ∀ i, 0 ≤ x i := fun i => abs_nonneg _
    have he : bernoulli s 0 f = f := by
      funext t
      simp [bernoulli]
    have hb := bernoulli_diff hs hf (x := 0) le_rfl (hz m)
    rw [he] at hb
    have hd := contraction hs hz hb (range m)
    rw [Real.dist_eq]
    unfold h
    rw [range_add_one, inserted _ _ _ notMem_range_self]
    simpa [x, sq] using hd
  have hc : CauchySeq h := cauchySeq_of_summable_dist
    (((squares z).mul_left (s*L)).of_nonneg_of_le (fun _ => dist_nonneg) hstep)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto h atTop (𝓝 (limUnder atTop h))
  rw [ha.limUnder_eq]
  exact ha

private theorem kernel_diff (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) (z w : MassSpace) :
    |markKernel s f z - markKernel s f w| ≤ s * L * ‖z-w‖ * (‖z‖ + ‖w‖) := by
  apply le_of_tendsto' ((limit hs hf z).sub (limit hs hf w)).abs
  intro m
  rw [mul_assoc (s*L)]
  refine (finite_diff hs hf (fun i => abs_nonneg (z i)) (fun i => abs_nonneg (w i))
      (range m)).trans ?_
  exact mul_le_mul_of_nonneg_left (variation z w _) (mul_nonneg hs.le hL)

end Marking

/-- A Lipschitz test of marked mass gives a continuous kernel on ℓ².
See `lem:mark-continuity`. -/
theorem markContinuity (s L : ℝ) (f : ℝ → ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) :
    (∀ z : MassSpace, Tendsto (fun m => finiteMark s f (fun i => |z i|) (range m))
      atTop (𝓝 (markKernel s f z))) ∧
    (∀ z w : MassSpace, |markKernel s f z - markKernel s f w| ≤
      s * L * ‖z-w‖ * (‖z‖ + ‖w‖)) ∧ Continuous (markKernel s f) := by
  have h := Marking.kernel_diff hs hL hf
  refine ⟨Marking.limit hs hf, h, continuous_iff_continuousAt.mpr ?_⟩
  intro w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun z => h z w)
  have hc : Continuous (fun z : MassSpace => s * L * ‖z-w‖ * (‖z‖ + ‖w‖)) := by fun_prop
  simpa using hc.tendsto w

end Entrance
