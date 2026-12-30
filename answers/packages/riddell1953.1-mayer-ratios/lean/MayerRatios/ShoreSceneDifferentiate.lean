module

public import MayerRatios.ShoreSceneScale
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f h : Space d → ℝ} {M t z : ℝ}
    {U V : ℝ → Scene d → ℝ}

lemma slice_continuous (hf : Repulsive f) (hh : Field h)
    (hu : ∀ t ∈ Set.Icc 0 z, Measurable (U t))
    (hc : ∀ Y, ContinuousOn (fun t => U t Y) (Set.Icc 0 z))
    (hb : ∀ t ∈ Set.Icc 0 z, ∀ Y, |U t Y| ≤ M) (n : ℕ) :
    ContinuousOn (fun t => slice f h n (U t)) (Set.Icc 0 z) := by
  refine continuousOn_of_dominated
    (F := fun t (Y : Fin n → Space d) => weighted f h Y * U t ⟨n,Y⟩)
    (fun t ht => (slice_int hf hh (hu t ht) (hb t ht) n).aestronglyMeasurable)
    ?_ ((Fields.weighted_int hf hh n).mul_const M) ?_
  · intro t ht
    filter_upwards with Y
    rw [norm_mul, Real.norm_of_nonneg (Fields.weighted_nonneg hf hh Y), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb t ht _) (Fields.weighted_nonneg hf hh Y)
  exact Eventually.of_forall fun Y => continuousOn_const.mul (hc ⟨n,Y⟩)

lemma slice_derivative (hf : Repulsive f) (hh : Field h)
    (hu : ∀ t ∈ Set.Icc 0 z, Measurable (U t))
    (hv : ∀ t ∈ Set.Ioo 0 z, Measurable (V t))
    (hd : ∀ t ∈ Set.Ioo 0 z, ∀ Y, HasDerivAt (fun s => U s Y) (V t Y) t)
    (hb : ∀ t ∈ Set.Icc 0 z, ∀ Y, |U t Y| ≤ M)
    (hb' : ∀ t ∈ Set.Ioo 0 z, ∀ Y, |V t Y| ≤ M)
    (n : ℕ) (ht : t ∈ Set.Ioo 0 z) :
    HasDerivAt (fun s => slice f h n (U s)) (slice f h n (V t)) t := by
  have hi (s : ℝ) (hs : s ∈ Set.Ioo 0 z) :=
    slice_int hf hh (hu s (Set.Ioo_subset_Icc_self hs)) (hb s (Set.Ioo_subset_Icc_self hs)) n
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (Y : Fin n → Space d) => weighted f h Y * U s ⟨n,Y⟩)
    (F' := fun s (Y : Fin n → Space d) => weighted f h Y * V s ⟨n,Y⟩)
    (Ioo_mem_nhds ht.1 ht.2) ?_ (hi t ht)
    (slice_int hf hh (hv t ht) (hb' t ht) n).aestronglyMeasurable
    ?_ ((Fields.weighted_int hf hh n).mul_const M) ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hi s hs).aestronglyMeasurable
  · filter_upwards with Y
    intro s hs
    rw [norm_mul, Real.norm_of_nonneg (Fields.weighted_nonneg hf hh Y), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb' s hs _) (Fields.weighted_nonneg hf hh Y)
  · exact Eventually.of_forall fun Y s hs => (hd s hs ⟨n,Y⟩).const_mul _

def changeTerm (f h : Space d → ℝ) (U V : ℝ → Scene d → ℝ) (n : ℕ) (t : ℝ) :=
  speed t n * slice f h n (U t) + scale t n * slice f h n (V t)

lemma change_sum (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t)
    (hu : Measurable (U t)) (hv : Measurable (V t))
    (hb : ∀ Y, |U t Y| ≤ M) (hb' : ∀ Y, |V t Y| ≤ M) :
    HasSum (fun n => changeTerm f h U V n t)
      (∫ Y, V t Y + arrival f h (U t) Y ∂ensemble f h t) := by
  have hi := observable_int hf hh ht hv hb'
  have ha := observable_int hf hh ht (arrival_measurable hf hh hu) (arrival_bound hf hh hb)
  rw [integral_add hi ha, add_comm]
  exact (speed_series hf hh ht hu hb).add (slice_series hf hh ht hi)

end
end MayerRatios.Shore.Process
