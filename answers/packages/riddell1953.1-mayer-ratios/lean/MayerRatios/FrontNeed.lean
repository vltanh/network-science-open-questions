module

public import MayerRatios.FrontBound
public import MayerRatios.FrontJensen
public import MayerRatios.ZerosGas

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Metric
open Shore
variable {r ε L h : ℝ}

lemma oneZero {Z : ℂ → ℂ} (hd : Differentiable ℂ Z) {U : Set ℂ}
    (hz : ∃ z ∈ U, Z z = 0) : zerosAtLeast Z U 1 := by
  obtain ⟨a,ha,he⟩ := hz
  refine ⟨1,by simp,fun _ => a,fun _ => ha,dslope Z a,
    fun z => ((hd.analyticAt z).dslope a).differentiableAt,fun z => ?_⟩
  have ht := sub_smul_dslope Z a z
  rw [smul_eq_mul,he,sub_zero,mul_comm] at ht
  simpa using ht.symm

lemma edge_ball (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (-(r:ℂ)) (s-r)) : ‖z‖ ≤ s := by
  have ht := norm_sub_norm_le z (-(r:ℂ))
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le] at ht
  rw [mem_ball,dist_eq_norm] at hz
  linarith

/-- Volume of the exceptional set bounds the count, uniformly in the shape. -/
theorem necessary (hd : 0 < d) (hf : Repulsive f) (hL : 0 < L) (hh : 0 < h) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
      ∀ u : ℝ, zerosAtLeast (gasSum f A) (ball (-(radius f:ℂ)) ε) u →
        u ≤ C * volume.real (centres A L h) := by
  obtain ⟨s,M,hs,hM,hc⟩ := spare hf (start hd hf) (weaken hf) (donate hf) hL hh
  have hR := Spread.positive hf
  have hs₀ := hR.trans hs
  obtain ⟨r,hr,hrs⟩ := exists_between hs
  have hr₀ := hR.trans hr
  have hl := Real.log_pos ((one_lt_div hr₀).mpr hrs)
  refine ⟨r-radius f,s * Real.exp (s*M*mass f) / Real.log (s/r),sub_pos.mpr hr,
    by positivity,fun A ha hv u hu => ?_⟩
  have hA : Region A := ⟨ha,Translation.finite hv⟩
  have he := centresMeas ha L h
  have hB := hA.diff he
  have hz := (Zeros.entire_region hf ha hA.fin).2.1
  obtain ⟨hb,hb',_⟩ := Zeros.entire_region hf hB.meas hB.fin
  have hp := hc _ hB.meas (lacks A L h)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  exact diskCount hr₀ hrs (fun _ => edge_ball hR) hz hb hb'
    (fun _ => compare hf hA he (Cover.centres_sub A L h) hs₀ hM hp) hu

end
end MayerRatios.Front
