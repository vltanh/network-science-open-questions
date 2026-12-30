module

public import MayerRatios.SoftDefs

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- The memory kernel along a new gap has a finite integral. -/
theorem corr_integrable (hf : Law f) (hp : State f p) (s : ℂ) (n : ℕ) :
    IntegrableOn (fun y : ℝ => Complex.exp (-s*y) * p y *
      (corr f s n (place f p y) - corr f s n (gap f))) (Set.Icc 0 6) := by sorry

/-- Equation `eq:memorybound`. Long gaps give a stronger bound on the difference. -/
theorem memory (hf : Law f) (hp : State f p) (hM : 1 ≤ M) (hs : ‖s‖ ≤ M)
    (hq : 0 < q) (hu : q ≤ 1) (h : short f ≤ q^2/(12*Real.exp (6*M))^2) (n : ℕ) :
    ‖corr f s n p‖ ≤ 12*Real.exp (6*M)*q^n ∧
    (Regular f p → ‖corr f s n p - corr f s n (gap f)‖ ≤ q^(n+1)) := by sorry

/-- Equation `eq:softlaw`. Each coefficient of the correction is entire. -/
theorem entire (hf : Law f) (hp : State f p) (n : ℕ) :
    Differentiable ℂ (fun s => corr f s n p) := by sorry

lemma corr_real (hf : Law f) (hp : State f p) (r : ℝ) (n : ℕ) :
    (corr f r n p).im = 0 := by sorry

end
end MayerRatios.Soft
