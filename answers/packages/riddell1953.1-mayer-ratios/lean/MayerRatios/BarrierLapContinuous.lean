module

public import MayerRatios.BarrierLapCoeff
public import MayerRatios.FiniteBulk

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter Topology Finset MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {x y : ℝ}

lemma section_volume (L : ℝ) : volume.real (sectionBox L) = max L 0 := by
  simp only [sectionBox,Measure.real,Real.volume_Icc_pi,Pi.zero_apply,sub_zero,
    Fin.prod_univ_one]
  by_cases h : 0 ≤ L
  · rw [ENNReal.toReal_ofReal h,max_eq_left h]
  rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h),ENNReal.toReal_zero,max_eq_right (le_of_not_ge h)]

/-- A domain increase costs at most its ideal gas increment. -/
lemma section_increment (hf : Repulsive f) (n : ℕ) (h : x ≤ y) :
    gasCoeff f (sectionBox y) n - gasCoeff f (sectionBox x) n ≤
      (max y 0)^n / n.factorial - (max x 0)^n / n.factorial := by
  have hin (L : ℝ) : Integrable (inside (ι := Fin n) (sectionBox L)) volume :=
    Canon.inside_int (Fin n) measurableSet_Icc (finite_box L)
  have hg (L : ℝ) : Integrable (Canon.gas (ι := Fin n) f (sectionBox L)) volume :=
    Canon.gas_int (Fin n) hf measurableSet_Icc (finite_box L)
  have he : (fun t => Canon.gas f (sectionBox y) t - Canon.gas f (sectionBox x) t) ≤
      (fun t : Fin n → Space 1 => inside (sectionBox y) t - inside (sectionBox x) t) := by
    intro t
    dsimp only
    rw [Canon.gas,Canon.gas,← sub_mul]
    refine mul_le_of_le_one_right (sub_nonneg.mpr ?_) (Canon.boltzmann_range hf t).2
    unfold inside
    apply Finset.prod_le_prod₀
    · exact fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    intro i _
    exact Set.indicator_le_indicator_of_subset (Set.Icc_subset_Icc_right
      (show (fun _ : Fin 1 => x) ≤ fun _ => y from fun _ => h)) (fun _ => zero_le_one) _
  have hb := integral_mono ((hg y).sub (hg x)) ((hin y).sub (hin x)) he
  simp only [Pi.sub_apply] at hb
  have hvol (L : ℝ) : (∫ t : Fin n → Space 1, inside (sectionBox L) t) = (max L 0)^n := by
    rw [Canon.inside_volume _ (show MeasurableSet (sectionBox L) from measurableSet_Icc),
      Fintype.card_fin,section_volume]
  rw [integral_sub (hg y) (hg x),integral_sub (hin y) (hin x),hvol,hvol] at hb
  rw [gasCoeff,gasCoeff,← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

lemma partition_summable (hf : Repulsive f) (L : ℝ) (z : ℂ) :
    Summable fun n => (gasCoeff f (sectionBox L) n : ℂ) * z^n :=
  Finite.gas_summable _ _ (Canon.gas_range hf measurableSet_Icc (finite_box L)) z

lemma partition_increment (hf : Repulsive f) (z : ℂ) (h : x ≤ y) :
    ‖gasSum f (sectionBox y) z - gasSum f (sectionBox x) z‖ ≤
      Real.exp (max y 0 * ‖z‖) - Real.exp (max x 0 * ‖z‖) := by
  have hx := partition_summable hf x z
  have hy := partition_summable hf y z
  have hx' := Real.summable_pow_div_factorial (max x 0 * ‖z‖)
  have hy' := Real.summable_pow_div_factorial (max y 0 * ‖z‖)
  simp only [gasSum,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [← hy.tsum_sub hx,← hy'.tsum_sub hx']
  refine (norm_tsum_le_tsum_norm (hy.sub hx).norm).trans ?_
  refine (hy.sub hx).norm.tsum_le_tsum (fun n => ?_) (hy'.sub hx')
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (section_mono hf n h)),norm_pow,mul_pow,mul_pow,
    ← div_mul_eq_mul_div,← div_mul_eq_mul_div,← sub_mul]
  exact mul_le_mul_of_nonneg_right (section_increment hf n h) (by positivity)

lemma continuous_partition (hf : Repulsive f) (z : ℂ) :
    Continuous (fun L : ℝ => gasSum f (sectionBox L) z) := by
  let g := fun L : ℝ => Real.exp (max L 0 * ‖z‖)
  have hg : Continuous g := by unfold g; fun_prop
  have hb (x y : ℝ) : dist (gasSum f (sectionBox y) z) (gasSum f (sectionBox x) z) ≤
      dist (g y) (g x) := by
    rw [dist_eq_norm,Real.dist_eq]
    rcases le_total x y with h|h
    · exact (partition_increment hf z h).trans (le_abs_self _)
    rw [norm_sub_rev,abs_sub_comm]
    exact (partition_increment hf z h).trans (le_abs_self _)
  rw [continuous_iff_continuousAt]
  intro x
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) ε hε
  exact ⟨δ,hδ,fun {y} hy => (hb x y).trans_lt (h hy)⟩

end
end MayerRatios.Barrier.Interval
