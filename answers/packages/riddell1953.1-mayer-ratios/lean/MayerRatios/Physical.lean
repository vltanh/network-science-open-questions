module

public import MayerRatios.Pressure
public import MayerRatios.Canon
public import MayerRatios.Overlap

@[expose] public section

namespace MayerRatios.Physical

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)}

lemma majorize (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (t : ℝ) (n : ℕ) :
    0 ≤ gasCoeff f D n * Real.exp t ^ n ∧
    gasCoeff f D n * Real.exp t ^ n ≤ (volume.real D * Real.exp t)^n / n.factorial := by
  obtain ⟨hl,hu⟩ := Canon.gas_range hf hD hV n
  rw [mul_pow,← div_mul_eq_mul_div]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right hu (by positivity)⟩

lemma partition_sum (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (t : ℝ) :
    HasSum (fun n => gasCoeff f D n * Real.exp t ^ n) (realPartition f D t) :=
  (Summable.of_nonneg_of_le (fun n => (majorize hf hD hV t n).1)
    (fun n => (majorize hf hD hV t n).2)
    (Real.summable_pow_div_factorial (volume.real D * Real.exp t))).hasSum

lemma real_bounds (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (t : ℝ) :
    1 ≤ realPartition f D t ∧ realPartition f D t ≤ Real.exp (volume.real D * Real.exp t) := by
  have h := partition_sum hf hD hV t
  constructor
  · simpa [realPartition,Canon.gas_zero f hD] using h.summable.le_tsum 0
      (fun n _ => (majorize hf hD hV t n).1)
  refine hasSum_le (fun n => (majorize hf hD hV t n).2) h ?_
  rw [show Real.exp (volume.real D * Real.exp t) =
      ∑' n : ℕ, (volume.real D * Real.exp t)^n / n.factorial by
        rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]]
  exact (Real.summable_pow_div_factorial _).hasSum

lemma positive (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (t : ℝ) :
    0 < realPartition f D t := zero_lt_one.trans_le (real_bounds hf hD hV t).1

lemma log_bounds (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (t : ℝ) :
    0 ≤ logPartition f D t ∧ logPartition f D t ≤ volume.real D * Real.exp t := by
  obtain ⟨h₁,h₂⟩ := real_bounds hf hD hV t
  exact ⟨Real.log_nonneg h₁,(Real.log_le_iff_le_exp (positive hf hD hV t)).mpr h₂⟩

end
end MayerRatios.Physical
