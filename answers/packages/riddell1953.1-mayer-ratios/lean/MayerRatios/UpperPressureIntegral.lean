module

public import MayerRatios.SlitDefs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Slit.Up

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

/-- Integrate a holomorphic kernel against a measure carried by a compact interval.
Joint continuity of the derivative supplies a local dominating constant. -/
lemma analytic_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ}
    (hk : IsCompact K) (hm : ∀ᵐ t ∂μ, t ∈ K) {U : Set ℂ} (ho : IsOpen U)
    {g g' : ℂ → ℝ → ℂ}
    (hg : ContinuousOn (fun p : ℂ × ℝ => g p.1 p.2) (U ×ˢ K))
    (hg' : ContinuousOn (fun p : ℂ × ℝ => g' p.1 p.2) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ t ∈ K, HasDerivAt (fun w => g w t) (g' z t) z) :
    AnalyticOnNhd ℂ (fun z => ∫ t, g z t ∂μ) U := by
  have hi {h : ℂ → ℝ → ℂ} (hc : ContinuousOn (fun p : ℂ × ℝ => h p.1 p.2) (U ×ˢ K))
      (z : ℂ) (hz : z ∈ U) : Integrable (h z) μ := by
    have hs : ContinuousOn (h z) K :=
      hc.comp (f := fun t => (z,t)) (by fun_prop) (fun _ ht => ⟨hz, ht⟩)
    have he : IntegrableOn (h z) K μ := hs.integrableOn_compact hk
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at he
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro z hz
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hn := closedBall_mem_nhds z hr
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod hk).exists_bound_of_continuousOn
    (hg'.mono (Set.prod_mono hb (Set.Subset.refl _)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := g') (bound := fun _ => C) hn ?_ (hi hg z hz)
    (hi hg' z hz).aestronglyMeasurable ?_ (integrable_const _) ?_).2.differentiableAt
      |>.differentiableWithinAt
  · filter_upwards [hn] with w hw
    exact (hi hg w (hb hw)).aestronglyMeasurable
  · filter_upwards [hm] with t ht
    exact fun w hw => hC (w,t) ⟨hw,ht⟩
  · filter_upwards [hm] with t ht
    exact fun w hw => hd w (hb hw) t ht

def region (R : ℝ) := {z : ℂ | 0 < z.im ∨ ‖z‖ < R⁻¹}

lemma open_region (R : ℝ) : IsOpen (region R) :=
  (isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_lt continuous_norm continuous_const)

lemma scale_norm {z : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(t:ℂ)*z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma star {R : ℝ} (hr : 0 < R) {z : ℂ} (hz : z ∈ region R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (t:ℂ)*z ∈ region R := by
  rcases hz with h | h
  · rcases ht.1.eq_or_lt with he | he
    · subst t
      exact Or.inr (by simpa using inv_pos.mpr hr)
    · exact Or.inl (by simpa [Complex.mul_im] using mul_pos he h)
  exact Or.inr ((scale_norm ht).trans_lt h)

/-- Integrate the derivative on the radial segment from zero to the activity. -/
def radial (g : ℂ → ℂ) (z : ℂ) := z * ∫ t in Set.Icc (0:ℝ) 1, g ((t:ℂ)*z)

lemma radial_analytic {R : ℝ} (hr : 0 < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (region R)) : AnalyticOnNhd ℂ (radial g) (region R) := by
  let K := Set.Icc (0:ℝ) 1
  have hK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hs : Set.MapsTo (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) (region R ×ˢ K) (region R) :=
    fun _ hp => star hr hp.1 hp.2
  have ha := analytic_integral (μ := volume.restrict K) (K := K) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) (open_region R)
    (g := fun w t => g ((t:ℂ)*w)) (g' := fun w t => deriv g ((t:ℂ)*w) * t)
    (hg.continuousOn.comp (by fun_prop) hs)
    ((hg.deriv.continuousOn.comp (by fun_prop) hs).mul (by fun_prop))
    (by
      intro z hz t ht
      have hd := (hg _ (star hr hz ht)).differentiableAt.hasDerivAt
      simpa using! hd.comp z ((hasDerivAt_id' z).const_mul (t:ℂ)))
  intro z hz
  exact analyticAt_id.mul (ha z hz)

end
end MayerRatios.Slit.Up
