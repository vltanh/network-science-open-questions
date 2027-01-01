module

public import Entrance.ForwardBase
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

theorem boundedLipTransfer (A : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    [@IsProbabilityMeasure MassSpace (borel MassSpace) μ]
    (h : ∀ f : MassSpace → ℝ, (∃ C : ℝ, ∀ z, |f z| ≤ C) →
      (∃ K : ℝ, 0 < K ∧ ∀ z w, |f z-f w| ≤ K * min 1 (dist z w)) →
      Tendsto (fun n => ∑ G, A.ν n G * f (masses (A.x n) G)) atTop (𝓝 (∫ z, f z ∂μ))) :
    MassLimit A μ := by
  let : MeasurableSpace MassSpace := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  let ν : ℕ → Measure MassSpace := fun n =>
    ∑ G, ENNReal.ofReal (A.ν n G) • Measure.dirac (masses (A.x n) G)
  have hp (n : ℕ) : IsProbabilityMeasure (ν n) := by
    have ht : ∑ G, A.ν n G = 1 := by
      simpa [avoidsEdges] using (A.edges n).2 ∅ (by simp)
    constructor
    simp only [ν,sum_apply,smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ => (A.edges n).1 G),ht,ENNReal.ofReal_one]
  have he (n : ℕ) (f : MassSpace → ℝ) :
      (∫ z, f z ∂ν n) = ∑ G, A.ν n G * f (masses (A.x n) G) := by
    dsimp only [ν]
    rw [integral_finsetSum_measure]
    · refine sum_congr rfl fun G _ => ?_
      rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal ((A.edges n).1 G)]
    intro G _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  let P : ℕ → ProbabilityMeasure MassSpace := fun n => ⟨ν n,hp n⟩
  let Q : ProbabilityMeasure MassSpace := ⟨μ,inferInstance⟩
  have ht : Tendsto P atTop (𝓝 Q) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨C,hC⟩ ⟨L,hL⟩
    have hb (x : MassSpace) : |f x| ≤ C + |f 0| := by
      have hc := hC x 0
      rw [Real.dist_eq] at hc
      simpa only [sub_zero] using (abs_sub_le (f x) (f 0) 0).trans (add_le_add_left hc _)
    let K := 1+|C|+(L:ℝ)
    have hk : 0 < K := by unfold K; positivity
    have hl (x y : MassSpace) : |f x-f y| ≤ K * min 1 (dist x y) := by
      rw [← Real.dist_eq]
      rcases le_total (dist x y) 1 with hx|hx
      · rw [min_eq_right hx]
        exact (hL.dist_le_mul x y).trans
          (mul_le_mul_of_nonneg_right (by unfold K;linarith [abs_nonneg C]) dist_nonneg)
      rw [min_eq_left hx,mul_one]
      exact (hC x y).trans (by unfold K; linarith [le_abs_self C,L.coe_nonneg])
    change Tendsto (fun n => ∫ z, f z ∂ν n) atTop (𝓝 (∫ z, f z ∂μ))
    simp_rw [he]
    exact h f ⟨_,hb⟩ ⟨K,hk,hl⟩
  intro f hf hb
  obtain ⟨C,hC⟩ := hb
  let g : BoundedContinuousFunction MassSpace ℝ :=
    { toFun := f
      continuous_toFun := hf
      map_bounded' := ⟨C+C,fun x y => by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (add_le_add (hC x) (hC y))⟩ }
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  change Tendsto (fun n => ∫ z, f z ∂ν n) atTop (𝓝 (∫ z, f z ∂μ)) at hg
  simp_rw [he] at hg
  exact hg

end Forward

end Entrance
