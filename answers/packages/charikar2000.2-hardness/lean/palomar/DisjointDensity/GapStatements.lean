module

public import DisjointDensity.KernelDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- The endpoint of the admissible interval for the matching weight. See `lem:coefficient`. -/
theorem coefficient (μ : ℝ) : Calibration μ ↔ coeff ≤ μ := by sorry

/-- The scalar comparison for a pair of unequal or incomplete sides. See `lem:calibration`. -/
theorem calibration (s t e n μ : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hn : s + t ≤ n) (he : e ≤ s) (hμ : Calibration μ) :
    n * e + s * t + n * μ * s ≤
      (2 * e + (n - s - t) / 2 + n * (1 / 2 + μ)) * Real.sqrt (s * t) := by sorry

/-- A loopless cut form attains its maximum on indicator vectors. See `lem:roundCut`. -/
theorem roundCut (V : Type) [Fintype V] (H : Kernel V) (hH : ∀ i, H i i = 0)
    (x : V → ℝ) (hx : Box x) :
    ∃ S : Finset V, form H x (fun i => 1 - x i) ≤ rectangle H S Sᶜ := by sorry

/-- Complete omitted vertices by unbiased independent choices. See `lem:completion`. -/
theorem completion (V : Type) [Fintype V] (H : Kernel V)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0)
    (S T : Finset V) (hst : Disjoint S T) :
    ∃ X : Finset V, rectangle H S T + ((Fintype.card V : ℝ) - #S - #T) / 4 ≤
      rectangle H X Xᶜ := by sorry

/-- A cut upper bound controls all disjoint rectangles. See `thm:transfer`. -/
theorem transfer (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0) (hR : Stochastic R)
    (hc : CutBound H γ) (hμ : Calibration μ) :
    UpperWeight (calibrated H R μ) (γ + 1 / 2 + μ) := by sorry

/-- A bisecting cut that crosses the entire auxiliary kernel attains the bound.
See `lem:attainment`. -/
theorem attainment (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (S : Finset V) (hS : 2 * #S = Fintype.card V)
    (hH : 2 * rectangle H S Sᶜ = γ * Fintype.card V) (hR : rectangle R S Sᶜ = #S) :
    rectangle (calibrated H R μ) S Sᶜ = (γ + 1 / 2 + μ) * scale S Sᶜ := by sorry

/-- Expander replacement changes the bilinear form by at most three mixing errors.
See `lem:replacement`. -/
theorem replacement (V : Type) [Fintype V] (A P B E R : Kernel V) (μ δ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hδ : 0 ≤ δ) (h : Near A P δ) (he : Near E (uniform V) δ) :
    Near (sparse A B E R μ) (calibrated (threeStep P B) R μ) (3 * δ) := by sorry

/-- A bilinear error bound perturbs every rectangular score by at most the same amount.
See `lem:robust`. -/
theorem robust (V : Type) [Fintype V] (A B : Kernel V) (δ : ℝ)
    (h : Near A B δ) (S T : Finset V) :
    |rectangle A S T - rectangle B S T| ≤ δ * scale S T := by sorry

end DisjointDensityChallenge
