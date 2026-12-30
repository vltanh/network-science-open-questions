module

public import MayerRatios.Physical
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace MayerRatios.Physical

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)}

lemma normalized (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (t r : ℝ) :
    HasSum (fun n => gasCoeff f D n * Real.exp (n*t-r))
      (realPartition f D t / Real.exp r) := by
  simp_rw [Real.exp_sub,Real.exp_natCast_mul,← mul_div_assoc]
  exact (partition_sum hf hD hV t).div_const _

lemma log_convex (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    ConvexOn ℝ Set.univ (logPartition f D) := by
  refine ⟨convex_univ,?_⟩
  intro t _ s _ a b ha hb hab
  have h (r : ℝ) : HasSum (fun n => gasCoeff f D n * Real.exp (n*r-logPartition f D r)) 1 := by
    have he := normalized hf hD hV r (logPartition f D r)
    rwa [show Real.exp (logPartition f D r) = realPartition f D r from
      Real.exp_log (positive hf hD hV r),div_self (positive hf hD hV r).ne'] at he
  let q := a*t + b*s
  let L := a*logPartition f D t + b*logPartition f D s
  change Real.log (realPartition f D q) ≤ L
  rw [Real.log_le_iff_le_exp (positive hf hD hV _),← div_le_one (Real.exp_pos _)]
  have hs := ((h t).mul_left a).add ((h s).mul_left b)
  rw [mul_one,mul_one,hab] at hs
  refine hasSum_le (fun n => ?_) (normalized hf hD hV q L) hs
  have hh := convexOn_exp.2 (Set.mem_univ (n*t-logPartition f D t))
    (Set.mem_univ (n*s-logPartition f D s)) ha hb hab
  simp only [smul_eq_mul] at hh
  rw [show (n:ℝ)*q-L = a*(n*t-logPartition f D t) + b*(n*s-logPartition f D s)
    by unfold q L; ring]
  linarith only [mul_le_mul_of_nonneg_left hh (Canon.gas_range hf hD hV n).1]

lemma box_convex (hf : Repulsive f) (N : ℕ) :
    ConvexOn ℝ Set.univ (boxPressure f N) := by
  have h := (log_convex hf (D := cube d N) measurableSet_Icc (Box.cubeFinite d N))
  refine ⟨convex_univ,?_⟩
  intro t ht s hs a b ha hb hab
  have hc := div_le_div_of_nonneg_right (h.2 ht hs ha hb hab)
    (show 0 ≤ (N:ℝ)^d by positivity)
  simp only [smul_eq_mul,boxPressure] at hc ⊢
  rw [add_div,mul_div_assoc,mul_div_assoc] at hc
  exact hc

lemma on_cubes (hf : Repulsive f) (N : ℕ) (t : ℝ) :
    0 ≤ boxPressure f N t ∧ boxPressure f N t ≤ Real.exp t := by
  obtain ⟨hl,hh⟩ := log_bounds hf (D := cube d N) measurableSet_Icc (Box.cubeFinite d N) t
  rw [Box.cubeVolume] at hh
  refine ⟨div_nonneg hl (by positivity),(div_le_div_of_nonneg_right hh (by positivity)).trans ?_⟩
  rw [mul_comm,mul_div_assoc]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (div_self_le_one _)

lemma log_mono (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤) (h : D ⊆ E) (t : ℝ) :
    logPartition f D t ≤ logPartition f E t := by
  refine Real.log_le_log (positive hf hD hV t) (hasSum_le (fun n => ?_)
    (partition_sum hf hD hV t) (partition_sum hf hE hW t))
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
  refine integral_mono (Canon.gas_int _ hf hD hV) (Canon.gas_int _ hf hE hW) fun x =>
    mul_le_mul_of_nonneg_right ?_ (Canon.boltzmann_range hf x).1
  apply prod_le_prod₀ (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  intro i _
  by_cases hx : x i ∈ D
  · simp [hx,h hx]
  rw [Set.indicator_of_notMem hx]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end
end MayerRatios.Physical
