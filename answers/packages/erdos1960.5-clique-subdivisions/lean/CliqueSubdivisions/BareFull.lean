module

public import CliqueSubdivisions.BareProfile
public import CliqueSubdivisions.BareSmall

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Bare

theorem full_histogram (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) :
    Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by
  let Z n := max (z n) (cutoff n)
  let W : ∀ n, EdgeSet n → ℝ := fun n =>
    if cutoff n ≤ z n then w n else independent (Z n / ((n:ℝ) * (1 - Real.exp (-Z n))))
  have hZ : ∀ᶠ n in atTop, 0 < Z n :=
    hz.mono fun n h => h.trans_le (le_max_left _ _)
  have hsZ : Tendsto Z atTop (𝓝 0) := by
    simpa only [max_self] using hs.max cutoff_zero
  have hgZ : Tendsto (fun n : ℕ => (n:ℝ) * Z n ^ 3 / Real.log n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ cutoff_growth
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hc : 0 ≤ cutoff n := by unfold cutoff; positivity
    have hle : cutoff n ≤ Z n := le_max_right _ _
    gcongr
  have hW : ∀ᶠ n in atTop, AtParameter n (Z n) (W n) := by
    filter_upwards [hw] with n h
    by_cases hc : cutoff n ≤ z n
    · simpa only [Z, W, ite_eq_left hc, max_eq_left hc] using h
    · exact Or.inl (ite_eq_right hc)
  have H := bare_histogram Z W hZ hsZ hgZ hW
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (Histogram.variation_nonneg _ _), ?_⟩
  intro ε he
  filter_upwards [hz, hw, small_histogram he, H.eventually_lt_const he] with n hn hw' hl hu
  by_cases hc : cutoff n ≤ z n
  · simpa only [Z, W, ite_eq_left hc, max_eq_left hc] using hu
  · exact hl _ _ hn (le_of_not_ge hc) hw'

end Bare
end CliqueSubdivisions
