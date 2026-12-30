module

public import MayerRatios.RodsAtomReplace
public import MayerRatios.RodsSeries

@[expose] public section

namespace MayerRatios.Rods.Atomic

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {b : ℝ}

lemma series (ht : Thresholds 1 τ) (μ : Measure Axis) [IsFiniteMeasure μ] (z : ℂ) :
    HasSum (fun n => (coefficient μ τ none n : ℂ) * z^n) (grand μ τ none z) :=
  (Finite.gas_summable _ _ (power_bound (μ := μ) ht none) z).hasSum

lemma no_sites (ht : Thresholds 1 τ) (z : ℂ) : grand 0 τ none z = 1 := by
  rw [grand,tsum_eq_single 0]
  · simp [firstCoeff]
  intro n hn
  obtain ⟨hl,hu⟩ := power_bound (μ := 0) ht none n
  have h : coefficient 0 τ none n = 0 := le_antisymm (by simpa [zero_pow hn] using hu) hl
  simp [h]

/-- For an occupied site the remaining activity measure is weighted by the allowed gaps. -/
lemma add_site (ht : Thresholds 1 τ) (μ : Measure Axis) [IsFiniteMeasure μ]
    (x : Axis) (hb : 0 ≤ b) (z : ℂ) :
    grand (extend x b μ) τ none z =
      grand μ τ none z + (b:ℂ) * z * grand (tilt τ x μ) τ none z := by
  let := tilt_finite ht x μ
  let := extend_finite x b μ
  apply sub_eq_iff_eq_add'.mp
  refine ((series ht (extend x b μ) z).sub (series ht μ z)).unique ?_
  rw [← hasSum_nat_add_iff' 1,sum_range_one,firstCoeff,firstCoeff,sub_self,sub_zero]
  refine ((series ht (tilt τ x μ) z).mul_left _).congr_fun fun n => ?_
  rw [← sub_mul,← Complex.ofReal_sub,coefficient_extend μ x ht hb,
    Complex.ofReal_mul,pow_succ]
  ring

lemma sites_cons (s b : ℝ) (A : Sites) :
    atSites ((s,b)::A) = extend (fun _ => s) b (atSites A) := by
  simp [atSites,extend]

lemma sites_finite (A : Sites) : IsFiniteMeasure (atSites A) := by
  induction A with
  | nil =>
    rw [show atSites [] = 0 by simp [atSites]]
    infer_instance
  | cons p A ih =>
    rcases p with ⟨s,b⟩
    rw [sites_cons]
    exact extend_finite _ _ _

lemma tilt_sites (τ : Measure ℝ) (s : ℝ) (A : Sites) :
    tilt τ (fun _ => s) (atSites A) = atSites (A.map (attenuate τ s)) := by
  induction A with
  | nil => simp [atSites,tilt]
  | cons p A ih =>
    rcases p with ⟨t,c⟩
    have he : gap τ (fun _ => s) (fun _ => t) = allowed τ |s-t| := by
      simp [gap,thresholdGas,allowed]
    have hg : 0 ≤ allowed τ |s-t| := measureReal_nonneg
    rw [sites_cons,List.map_cons,show attenuate τ s (t,c) = (t,c*allowed τ |s-t|) from rfl,
      sites_cons,← ih]
    unfold tilt extend
    rw [withDensity_add_measure,withDensity_smul_measure,dirac_withDensity,
      smul_smul,he,ENNReal.ofReal_mul' hg]

lemma attenuated_nonneg (τ : Measure ℝ) (s : ℝ) {A : Sites} (ha : ∀ p ∈ A, 0 ≤ p.2) :
    ∀ p ∈ A.map (attenuate τ s), 0 ≤ p.2 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact mul_nonneg (ha _ hq) measureReal_nonneg

end
end MayerRatios.Rods.Atomic
