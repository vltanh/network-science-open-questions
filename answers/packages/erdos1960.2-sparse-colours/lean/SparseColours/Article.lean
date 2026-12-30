module

public import SparseColours.ArticleDefs
public import SparseColours.Stopped

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

open Filter Topology

theorem chromatic_law : ChromaticLaw where
  first_gap := initial_gap (q:=3) le_rfl
  palette_separation := @palette_separation
  convergence q _ hq := by
    simpa [budget] using
      (iid_threshold hq (s:=0) (R:=0) le_rfl (by simp)).2
  typical := @typical
  critical_choices := @critical_choices
  critical_mixture := @critical_mixture
  floor_chromatic := @floor_chromatic

theorem crossing_window : CrossingWindow where
  simple_variance := @simple_variance
  linear_lower := @linear_lower
  sharp_window := @sharp_window
  local_mass := @local_mass
  two_tails := @two_tails
  late_mass := @late_mass

theorem defect_curve : DefectCurve where
  threshold_location := @threshold_location
  budget_curve := @budget_curve
  uniform_location _ _ hq R := uniform_upper hq R
  failure_sides := @failure_sides
  critical_probabilities := @critical_probabilities
  critical_extremes := @critical_extremes
  critical_interior := @critical_interior
  floor_probability := @floor_probability
  quadratic_onset := @quadratic_onset

theorem main_answer : MainAnswer where
  toWidthLaw := crossing_window.toWidthLaw
  restart_mean := @restart_mean

theorem location_law : LocationLaw := defect_curve.toLocationLaw

theorem critical_tests : CriticalTests := defect_curve.toCriticalTests

theorem local_law : LocalLaw := crossing_window.toLocalLaw

theorem occupation_estimates : OccupationEstimates where
  stopped_weight := @stopped_weight
  exponential_occupation := @exponential_occupation
  capped_variance := @capped_variance
  late_independent := @late_independent
  uniform_occupation := @uniform_occupation

theorem leaf_comparison : LeafComparison where
  sensitivity := @sensitivity
  hellinger := @hellinger

end SparseColours.Occ
