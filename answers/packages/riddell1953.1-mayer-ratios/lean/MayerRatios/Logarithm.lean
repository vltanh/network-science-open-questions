module

public import MayerRatios.Canon
public import MayerRatios.Bulk
public import MayerRatios.Finite

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Finite regions have a zero-free closed disk, including the critical circle. -/
theorem volumeExp {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤)
    (z : ℂ) (hz : ‖z‖ ≤ radius f) :
    Summable (fun n => (gasCoeff f D n : ℂ) * z^n) ∧
    Summable (fun n => (clusterCoeff f D n : ℂ) * z^n) ∧
    gasSum f D z = Complex.exp (clusterSum f D z) ∧ gasSum f D z ≠ 0 ∧
    Real.exp (-(2*volume.real D / mass f)) ≤ ‖gasSum f D z‖ := by
  exact Finite.volumeExp volumeRecursion volumeBound hd hf hD hV z hz

end
end MayerRatios
