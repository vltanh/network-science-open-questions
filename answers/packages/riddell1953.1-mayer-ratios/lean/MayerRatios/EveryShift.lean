module

public import MayerRatios.TailTests
public import MayerRatios.UpperPressure
public import MayerRatios.GlueRay
public import MayerRatios.CompactMoment
public import MayerRatios.SmoothOrder

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi Slit Variation

/-- Positive squares on a single tail give a holomorphic pressure in the upper half-plane. -/
lemma Slit.upperOfSquares {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (j : ℕ)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (fun n => moment f (n+j)) k c) :
    ∃ r : ℝ, 0 < r ∧ ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P {z | 0 < z.im ∨ ‖z‖ < r} ∧
      ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (physicalPressure f (Real.log x) : ℂ) := by
  have hr := inv_pos.mpr (activityLaw hd hf).1
  have hu (n : ℕ) : |moment f (n+j)| ≤ (radius f)⁻¹ ^ j *
      (radius f)⁻¹ ^ n := by
    rw [moment_eq_raw hf,abs_of_pos (raw_pos hd hf _),← pow_add,Nat.add_comm j n]
    exact raw_upper hd hf _
  obtain ⟨μ,hm,hx,hv⟩ := compactMoment (pow_pos hr j) hr hu hs
  exact upperPressure hd hf j hm hr hx hv

/-- If all squares in a single tail are positive, the pressure extends across the upper
half-plane. Local inverse laws on the positive real axis give the right half-plane. -/
lemma Slit.repair {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) (j : ℕ)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (fun n => moment (shell b) (n+j)) k c) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
      ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell b) t : ℂ) := by
  obtain ⟨r,hr',P,ha,he⟩ := Slit.upperOfSquares (by decide) (gas_shell b) j hs
  obtain ⟨F,hF,h⟩ := glueRay (physical_germ hb) hr' ha he
  exact ⟨F,hF,fun t => by simpa only [ray,Real.log_exp] using h _ (Real.exp_pos t)⟩

/-- Deleting any finite prefix still leaves a negative square for narrow gaps. -/
theorem everyShiftFails :
    ∀ᶠ b : ℝ in 𝓝[>] 3, Repulsive (shell b) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment (shell b) (n+j)) k c < 0 := by
  apply whole_interval
  filter_upwards [nonrealObstruction,eventually_gt_atTop (2:ℝ)] with L hh hl
  refine ⟨hh.1,fun j => ?_⟩
  by_contra! h
  exact hh.2 (Slit.repair (opening_range hl) j h)

end
end MayerRatios
