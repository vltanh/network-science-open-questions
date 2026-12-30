module

public import MayerRatios.SmoothSpaceClosed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology MeasureTheory
open scoped Classical ContDiff
noncomputable section

private lemma to_family {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hs : tsupport f = Set.Icc (1:ℝ) 2) (hm : (∫ x, f x) = 1) :
    ∃ u : Family, ⇑(u.val 0) = f := by
  have hk (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ Set.Icc (1:ℝ) 2 := by
    induction n with
    | zero => rw [iteratedDeriv_zero,hs]
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hd (n : ℕ) : Differentiable ℝ (iteratedDeriv n f) :=
    hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  let v : ℕ → CompactlySupportedContinuousMap ℝ ℝ := fun n =>
    ⟨⟨iteratedDeriv n f,(hd n).continuous⟩,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hk n)⟩
  let u : Jets := fun n => (v n).toBoundedContinuousFunction
  have h₀ : ⇑(u 0) = f := iteratedDeriv_zero
  refine ⟨⟨u,?_⟩,h₀⟩
  refine ⟨fun x => ?_,fun n x hx => ?_,?_,fun n x => ?_⟩
  · rw [h₀]
    exact hn x
  · by_contra h
    exact hx (hk n (subset_closure (show x ∈ Function.support (iteratedDeriv n f) from h)))
  · rw [h₀]
    exact hm
  change HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x
  rw [iteratedDeriv_succ]
  exact (hd n x).hasDerivAt

/-- Strict positivity in the interior is possible. -/
theorem positiveBump : ∃ u : Family, Positive u.val := by
  let b : ContDiffBump (3/2:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hs : tsupport (b.normed volume) = Set.Icc (1:ℝ) 2 := by
    rw [b.tsupport_normed_eq,Real.closedBall_eq_Icc]
    norm_num [b]
  have hp : Function.support (b.normed volume) = Set.Ioo (1:ℝ) 2 := by
    rw [b.support_normed_eq,Real.ball_eq_Ioo]
    norm_num [b]
  obtain ⟨u,hu⟩ := to_family b.contDiff_normed b.nonneg_normed hs b.integral_normed
  refine ⟨u,fun x hx => ?_⟩
  rw [hu]
  rw [← hp] at hx
  exact (b.nonneg_normed x).lt_of_ne (Ne.symm hx)

end
end MayerRatios.Sector.Smooth
