module

public import MayerRatios.ShoreSceneDifferentiate

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology MeasureTheory Process
open scoped Classical
noncomputable section

/-- The unnormalized law on marked configurations has finite mass. -/
theorem ensembleFinite {d : ℕ} {f h : Space d → ℝ} (hf : Repulsive f) (hh : Field h)
    {t : ℝ} (ht : 0 ≤ t) : IsFiniteMeasure (ensemble f h t) := by
  exact total_finite hf hh ht

/-- A time dependent observable has measurable integrals with respect to the marked law. -/
theorem ensembleMeasurable {d : ℕ} {f h : Space d → ℝ} (hf : Repulsive f)
    (hh : Field h) {X : Type} [MeasurableSpace X] {g : X → ℝ} (hg : Measurable g)
    (hn : ∀ x, 0 ≤ g x) {U : X → Scene d → ℝ} (hu : Measurable (Function.uncurry U))
    (hi : ∀ x, Integrable (U x) (ensemble f h (g x))) :
    Measurable (fun x => ∫ Y, U x Y ∂ensemble f h (g x)) := by
  have he : (fun x => ∫ Y, U x Y ∂ensemble f h (g x)) =
      fun x => ∑' n, scale (g x) n * slice f h n (U x) :=
    funext fun x => (slice_series hf hh (hn x) (hi x)).tsum_eq.symm
  rw [he]
  apply Measurable.tsum (f := fun n x => scale (g x) n * slice f h n (U x))
  intro n
  exact ((hg.pow_const n).div_const _).mul (slice_measurable hf hh hu n)

/-- With zero activity, only the empty configuration has mass. -/
theorem ensembleEmpty {d : ℕ} {f h : Space d → ℝ} (hf : Repulsive f) (hh : Field h)
    (U : Scene d → ℝ) :
    (∫ Y, U Y ∂ensemble f h 0) = U ⟨0,Fin.elim0⟩ := by
  let := singleton_scene d
  rw [empty_law hf hh, integral_dirac]

/-- Differentiate the weighted integral, including the point that arrives at time t. -/
theorem ensemblePath {d : ℕ} {f h : Space d → ℝ} (hf : Repulsive f) (hh : Field h)
    {z : ℝ} (hz : 0 < z) {U V : ℝ → Scene d → ℝ}
    (hu : ∀ t ∈ Set.Icc 0 z, Measurable (U t))
    (hv : ∀ t ∈ Set.Ioo 0 z, Measurable (V t))
    (hc : ∀ Y, ContinuousOn (fun t => U t Y) (Set.Icc 0 z))
    (hd : ∀ t ∈ Set.Ioo 0 z, ∀ Y, HasDerivAt (fun s => U s Y) (V t Y) t)
    {M : ℝ} (hm : 0 < M) (hb : ∀ t ∈ Set.Icc 0 z, ∀ Y, |U t Y| ≤ M)
    (hb' : ∀ t ∈ Set.Ioo 0 z, ∀ Y, |V t Y| ≤ M) :
    let P := fun t : ℝ => ∫ Y, U t Y ∂ensemble f h t
    ContinuousOn P (Set.Icc 0 z) ∧
      ∀ t ∈ Set.Ioo 0 z, HasDerivAt P
        (∫ Y, V t Y + (∫ x, h x * avail f Y x * U t (addPoint x Y)) ∂ensemble f h t) t := by
  let A (n : ℕ) (t : ℝ) := scale t n * slice f h n (U t)
  let K := ∫ x, h x
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 z) :
      HasSum (fun n => A n t) (∫ Y, U t Y ∂ensemble f h t) :=
    slice_series hf hh ht.1 (observable_int hf hh ht.1 (hu t ht) (hb t ht))
  constructor
  · have ha (n : ℕ) : ContinuousOn (A n) (Set.Icc 0 z) :=
      ContinuousOn.mul (by unfold scale; fun_prop) (slice_continuous hf hh hu hc hb n)
    have h := continuousOn_tsum ha (scale_summable z K M)
      (fun n t ht => scaled_bound hf hh hm (hb t ht) ht n)
    exact h.congr (fun t ht => (hs t ht).tsum_eq.symm)
  intro t ht
  have hd' (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 z) :
      HasDerivAt (A n) (changeTerm f h U V n s) s :=
    (scale_derivative s n).mul (slice_derivative hf hh hu hv hd hb hb' n hs)
  have hsum := (speed_summable z K M).add (scale_summable z K M)
  have HD := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hd'
    (fun n s hs' => by
      have hi := Set.Ioo_subset_Icc_self hs'
      exact (norm_add_le _ _).trans (add_le_add (speed_bound hf hh hz (hb s hi) hi n)
        (scaled_bound hf hh hm (hb' s hs') hi n)))
    ht (hs t (Set.Ioo_subset_Icc_self ht)).summable ht
  have hi := Set.Ioo_subset_Icc_self ht
  have hdv := change_sum hf hh ht.1.le (hu t hi) (hv t ht) (hb t hi) (hb' t ht)
  rw [hdv.tsum_eq] at HD
  apply HD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
  exact (hs s (Set.Ioo_subset_Icc_self hs')).tsum_eq.symm

end
end MayerRatios.Shore
