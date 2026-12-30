module

public import MayerRatios.SmoothPairScale
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical ContDiff
noncomputable section

namespace Pair

variable {u : Jets} {d : ℝ}

/-- Pull back the derivative coordinates along a dilation centered at the right endpoint. -/
def pull (u : Jets) (n : ℕ) (d : ℝ) :=
  (u n).compContinuous ⟨fun x => 1 + d*(x-(2-1/d)), by fun_prop⟩

lemma variation (hu : Density u) (n : ℕ) (x y : ℝ) :
    ‖u n y - u n x‖ ≤ ‖u (n+1)‖ * ‖y-x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := u n)
    (fun t _ => (hu.slope n t).differentiableAt) (fun t _ => ?_) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  rw [(hu.slope n t).deriv]
  exact (u (n+1)).norm_coe_le_norm t

lemma pull_bound (hu : Density u) (n : ℕ) (hd : 1 < d) :
    ‖pull u n d - u n‖ ≤ ‖u (n+1)‖ * (d-1) := by
  have hd' := zero_lt_one.trans hd
  have ht := sub_pos.mpr hd
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ‖u (n+1)‖ * (d-1))).mpr
  intro x
  change ‖u n (1+d*(x-(2-1/d))) - u n x‖ ≤ _
  rw [show 1+d*(x-(2-1/d)) = 2+d*(x-2) by field_simp; ring]
  by_cases hx : x ∈ Set.Icc (1:ℝ) 2
  · refine (variation hu n x _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [show 2 + d*(x-2) - x = (d-1)*(x-2) by ring,norm_mul,Real.norm_of_nonneg ht.le]
    apply mul_le_of_le_one_right ht.le
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have hy : 2+d*(x-2) ∉ Set.Icc (1:ℝ) 2 := by
    intro he
    apply hx
    constructor
    · by_contra! h
      nlinarith only [h,he.1,hd]
    · by_contra! h
      nlinarith only [h,he.2,hd']
  rw [hu.support n x hx,hu.support n _ hy,sub_zero,norm_zero]
  positivity

lemma contract (hu : Density u) :
    Tendsto (fun d => rescale u (2-1/d) d) (𝓝[>] 1) (𝓝 u) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  refine tendsto_pi_nhds.mpr fun n => ?_
  have hp : Tendsto (pull u n) (𝓝[>] 1) (𝓝 (u n)) := by
    have h := (hi.sub_const 1).const_mul ‖u (n+1)‖
    rw [sub_self,mul_zero] at h
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ h)
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact pull_bound hu n hd
  have h := (hi.pow (n+1)).smul hp
  rw [one_pow,one_smul] at h
  exact h

end Pair

end
end MayerRatios.Sector.Smooth
