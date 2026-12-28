module

public import CycleTrace.Graph
public import CycleTrace.Analytic
public import CycleTrace.Spectral
public import CycleTrace.Orders
public import CycleTrace.Threshold

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- Aggregate cutoff given the Taylor, growth, detection and radius estimates. See `thm:cutoff`. -/
theorem cutoff (d : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hd : 2 ≤ d) (hs : 0 < s) (he : s^2 = ((2*d-1 : ℕ) : ℝ))
    (hc : 0 ≤ C) (hT : Expansion (d+1) (2*d-1) T A C h)
    (hb : ∀ i < d+1, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hdet : Detects (d+1) (2*d-1) A μ)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Fits (d+1) (2*d-1) s T ↔ d ≤ 92 := by
  exact (criterion (d+1) (2*d-1) s C h T A μ (by omega) (by omega)
    hs he hc hT hb hdet).trans (threshold d μ hd hn hu hl h2)

end CycleTrace
