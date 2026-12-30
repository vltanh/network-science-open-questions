module

public import MayerRatios.SlitAxis
public import MayerRatios.MonotoneMoments

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi Threshold

lemma threshold_shift {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) (j : ℕ) (k : ℕ) :
    good (fun n => moment (thresholdGas τ) (n+j)) k := by
  obtain ⟨u,D,hc,_,hm,_⟩ := curve ht
  apply strictShift (by decide) (thresholdTransform ht).1
  intro m c
  rw [funext hm,moment_form hc c j]
  refine div_nonneg (integral_nonneg_of_ae ?_) Real.pi_pos.le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact mul_nonneg (pow_nonneg (hc.range hy).1 _) (sq_nonneg _)

lemma zero_gap : thresholdGas (Measure.dirac (6:ℝ)) = shell 3 := by
  funext x
  simp only [thresholdGas,shell,Measure.real,Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply,Set.mem_Iic]
  split_ifs <;> norm_num <;> grind

lemma narrow_pos (j m : ℕ) : good (fun n => moment (shell 3) (n+j)) m := by
  rw [← zero_gap]
  apply threshold_shift (a := 6)
  refine ⟨by norm_num,inferInstance,?_,?_⟩
  · simp
  intro b hb
  rw [Measure.dirac_apply_of_mem (show (6:ℝ) ∈ Set.Iio b from hb)]
  exact one_pos

/-- Every fixed test with a fixed shift passes in a sufficiently small right neighbourhood. -/
theorem fixedShiftPasses (j m : ℕ) :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∀ c : Fin m → ℝ, c ≠ 0 →
      0 < hankel (fun n => moment (shell b) (n+j)) m c := by
  let S := Set.Icc (3:ℝ) 6
  let a : S := ⟨3,by norm_num [S]⟩
  let u := fun b : S => fun n : ℕ => moment (shell b) (n+j)
  have hc : ∀ n, Continuous fun b => u b n :=
    fun n => continuous_shell (fun b : S => (shellPressure b b.property).2) (n+j)
  have ho := open_good hc m
  have hv : a ∈ {b | good (u b) m} := narrow_pos j m
  obtain ⟨T,hT,ht⟩ := isOpen_induced_iff.mp ho
  rw [← ht] at hv
  filter_upwards [Ioo_mem_nhdsGT (show (3:ℝ) < 6 by norm_num),
    mem_nhdsWithin_of_mem_nhds (hT.mem_nhds (show (3:ℝ) ∈ T from hv))] with b hb h
  let w : S := ⟨b,hb.1.le,hb.2.le⟩
  have hh : w ∈ Subtype.val ⁻¹' T := h
  rw [ht] at hh
  exact hh

end
end MayerRatios
