module

public import CliqueSubdivisions.BareMaximum
public import CliqueSubdivisions.GrowthPoisson

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

theorem tcl_normal (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (x : ℝ)
    (hx : Tendsto (fun n => (Λ n (z n) (d n) - (d n + 1 : ℕ)) / Real.sqrt (d n + 1 : ℕ))
      atTop (𝓝 x)) :
    Tendsto (fun n => prob (w n) (fun S => d n + 1 ≤ tcl S)) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x))) := by
  have hb : Tendsto (fun n => d n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (d n)) hd
  have ht := poisson_tail_normal (fun n => d n + 1) hb (fun n => Λ n (z n) (d n)) x hx
  have he : Tendsto (fun n => prob (w n) (fun S => d n + 1 ≤ tcl S) -
      tail (Λ n (z n) (d n)) (d n + 1)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hd.eventually (eventually_ge_atTop 3),
      uniform_tcl z w hz hs hg hw hp ε hε] with n h h'
    rw [Real.dist_eq, sub_zero]
    exact h' (d n) h
  simpa only [sub_add_cancel, zero_add] using he.add ht

end Bare
end CliqueSubdivisions
