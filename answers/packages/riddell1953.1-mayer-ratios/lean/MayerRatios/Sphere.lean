module

public import MayerRatios.Logarithm
public import MayerRatios.Pressure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The hard-sphere interaction satisfies the assumptions. -/
theorem sphereRepulsive : Repulsive hardCore := by
  let B : Set (Space 3) := {x | (∑ j, (x j)^2) < 1}
  have ho : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : Space 3) ∈ B := by simp [B]
  have hb : B ⊆ Set.Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)) := by
    intro x hx
    have hs (j : Fin 3) : (x j)^2 < 1 :=
      lt_of_le_of_lt (single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _)
        (mem_univ j)) hx
    exact ⟨fun j => by change -1 ≤ x j; nlinarith [hs j],
      fun j => by change x j ≤ 1; nlinarith [hs j]⟩
  have hf : volume B ≠ ⊤ := measure_ne_top_of_subset hb isCompact_Icc.measure_ne_top
  have eq : hardCore = B.indicator (1 : Space 3 → ℝ) := by
    funext x
    simp [hardCore,B,Set.indicator]
  constructor
  · rw [eq]
    exact measurable_const.indicator ho.measurableSet
  · rw [eq]
    exact (integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const hf)
  · intro x
    unfold hardCore
    split <;> norm_num
  · intro x
    unfold hardCore
    split <;> norm_num
  · intro x
    simp [hardCore]
  · rw [eq,integral_indicator_one ho.measurableSet]
    exact ENNReal.toReal_pos (ho.measure_pos volume ⟨0,h0⟩).ne' hf

namespace Physical

private lemma real_box {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {t : ℝ} (ht : ‖(Real.exp t : ℂ)‖ ≤ radius f) (N : ℕ) :
    (clusterSum f (cube d N) (Real.exp t) / (N:ℂ)^d).re = boxPressure f N t := by
  have h := volumeExp hd hf (D := cube d N) measurableSet_Icc (Box.cubeFinite d N)
    (Real.exp t) ht
  have e : gasSum f (cube d N) (Real.exp t) = (realPartition f (cube d N) t : ℂ) := by
    simp [gasSum,realPartition,Complex.ofReal_tsum]
  have hP : 0 ≤ realPartition f (cube d N) t := by
    have hc := (volumeRecursion hf (D := cube d N) measurableSet_Icc (Box.cubeFinite d N)).2.1
    exact tsum_nonneg fun n => mul_nonneg (hc n).1 (by positivity)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [boxPressure,logPartition,← Real.norm_of_nonneg hP,← Complex.norm_real,← e,
    h.2.2.1,Complex.norm_exp,Real.log_exp]

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries
    (hTherm : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
      (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
      ConvexOn ℝ Set.univ (physicalPressure f))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by
  have hz : ‖(Real.exp t : ℂ)‖ ≤ radius f := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact ht
  obtain ⟨hs,hl⟩ := bulkPressure hd hf
  let P := ∑' n, (mayer f n : ℂ) * (Real.exp t : ℂ)^n
  have hb : Tendsto (fun N => boxPressure f N t) atTop (𝓝 P.re) := by
    have h := hl.tendsto_at (x := (Real.exp t : ℂ)) hz
    exact (Complex.continuous_re.continuousAt.tendsto.comp h).congr
      (real_box hd hf hz)
  have hp := tendsto_nhds_unique ((hTherm hd hf).1 t) hb
  rw [hp,graphMayer_eq_mayer hf]
  refine ((hs _ hz).hasSum.mapL Complex.reCLM).congr_fun fun n => ?_
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
  rfl

end Physical
end
end MayerRatios
