module

public import CliqueSubdivisions.ExpClockPath

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

theorem counts_law {m : ℕ} (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (E : (Fin (m+1) → ℕ) → Prop) :
    law.real {ω | E (fun i => count (D i) (t i) ω)} = arrivalMass D (increments D t) E := by
  exact distribution h E

theorem clocks_law {m : ℕ} (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (h : Schedule D t)
    (b : Fin (m+1) → ℕ) :
    law.real {ω | ∀ i, Γ (D i) (b i) ω ≤ intensity (D i) (t i)} =
      arrivalMass D (increments D t) (fun z => ∀ i, b i ≤ z i) := by
  rw [←counts_law D t h]
  apply measureReal_congr
  filter_upwards [threshold_ae] with ω hω
  simp only [hω]

theorem regular_ae (T : ℝ) : ∀ᵐ ω ∂law, Regular T ω := by
  filter_upwards [strict_ae,escape_ae,threshold_ae,endpoint_ae T,separate_ae]
    with ω hs he hh hT hd
  exact ⟨hs,he,hh,fun d h => simple_path h (hs d) (hh d),fun d _ => hT d,hd⟩

end CliqueSubdivisions.Arrival.Exponential
