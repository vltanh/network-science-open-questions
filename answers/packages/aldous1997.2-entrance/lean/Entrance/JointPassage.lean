module

public import Entrance.InverseReadings

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m r k : ℕ} {s u h t : ℝ} {B : Ω → ℝ → ℝ} {A : GraphArray}
  {F : (Fin m → ℝ) → ℝ}

theorem clipped_tests (hB : Pure μ B) (ha : Scaling A t) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (r : ℕ) (hh : 0 < h) :
    tests (fun n => product μ (weight A n)) (fun n => clipped r h ∘ lifted A s n)
      μ (clipped r h ∘ target B t s) := by
  let U (k n : ℕ) := monitors r h k s ∘ rowPath A B n
  let V (k : ℕ) := monitors r h k s ∘ basePath B t
  have hm : Measurable (basePath B t) := by
    refine Measurable.of_eval fun _ => ?_
    exact (hB.measurableB.eval.add measurable_const |>.sub measurable_const).neg
  have ht := reading_tails hB ha hs
  have hx := fun n => lifted_meas (Ω := Ω) A s n
  have hy := target_meas hB t s
  refine sandwich (fun n => (clipped_meas _ _).comp (hx n))
    (fun n i => clipped_int (hx n) r h i)
    (clipped_limit hx hy ht r hh) U V
    (fun k n => (monitors_meas ..).comp (row_measurable A n hB))
    (fun k => (monitors_meas ..).comp hm)
    (fun k n i => monitor_int hh.le r k (s i) (row_measurable A n hB))
    (fun k ω i => monitor_bound hh.le r k (s i) (basePath B t ω))
    (row_order hB A r hh hs) (fun k => monitor_tests hB ha r hh k s)
    (fun k => monitor_coordinate hB ha r hh k s) ?_
  exact monitors_limit hs hB.measurableB hB.continuousB hB.brownian t hh r

theorem joint_tests (hB : Pure μ B) (ha : Scaling A t) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) :
    tests (fun n => product μ (weight A n)) (lifted A s) μ (target B t s) :=
  unclip (lifted_meas A s) (target_meas hB t s) (lifted_nn A s)
    (fun _ _ => passage_nonneg ..) (reading_tails hB ha hs)
    (fun k => clipped_tests hB ha hs ((k+1)^2) (resolution_pos k))

end Inverse

open Inverse

/-- Finite-dimensional convergence of the queue readings. See `lem:jointpassage`. -/
theorem jointPassage (A : GraphArray) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ) (ha : Scaling A t) (m : ℕ) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (F : (Fin m → ℝ) → ℝ) (hF : Continuous F) (hB : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    Tendsto (fun n => ∫ a, F (fun i => reading (A.x n) (A.q n) a (s i))
      ∂Fluctuation.clocks (fun i => A.q n * A.x n i)) atTop
      (𝓝 (∫ ω, F (fun i => passage (basePath B t ω) (s i)) ∂μ)) := by
  have h := Wiener.pureLaw hm hc hb
  have ht := tests_continuous (lifted_meas A s) (target_meas h t s)
    (joint_tests h ha hs) hF hB
  change Tendsto (fun n => ∫ a, F (reads A s n a)
    ∂Fluctuation.clocks (fun i => A.q n * A.x n i)) atTop (𝓝 (∫ ω, F (target B t s ω) ∂μ))
  simp_rw [raw_integral h A _ s hF]
  exact ht

end Forward
end Entrance
