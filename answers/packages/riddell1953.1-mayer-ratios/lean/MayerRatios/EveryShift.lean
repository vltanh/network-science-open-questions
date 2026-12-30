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

/-- If all squares in a single tail are positive, the pressure extends across the upper
half-plane. Local inverse laws on the positive real axis give the right half-plane. -/
lemma Slit.repair {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) (j : ℕ)
    (hs : ∀ k (c : Fin k → ℝ), 0 ≤ hankel (fun n => moment (shell b) (n+j)) k c) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
      ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell b) t : ℂ) := by
  have hf := gas_shell b
  have hr := inv_pos.mpr (activityLaw (by decide) hf).1
  have hu (n : ℕ) : |moment (shell b) (n+j)| ≤ (radius (shell b))⁻¹ ^ j *
      (radius (shell b))⁻¹ ^ n := by
    rw [moment_eq_raw hf,abs_of_pos (raw_pos (by decide) hf _),← pow_add,Nat.add_comm j n]
    exact raw_upper (by decide) hf _
  obtain ⟨μ,hm,hx,hv⟩ := compactMoment (pow_pos hr j) hr hu hs
  obtain ⟨r,hr',P,ha,he⟩ := upperPressure (by decide) hf j hm hr hx hv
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
