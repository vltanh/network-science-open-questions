module

public import MayerRatios.SwitchCompactNorm
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Compactness

open Barrier

variable {p δ : ℝ} {s t : ℂ}

open Metric

lemma region_closed (p : ℝ) : IsClosed (region p) := by
  have hT : Continuous T := by
    unfold T c
    fun_prop
  have hJ : Continuous (J p) := by
    unfold J c q
    fun_prop
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
      ((isClosed_le continuous_const hT).inter (isClosed_le continuous_const hJ)))

lemma pairs_closed (p δ : ℝ) :
    IsClosed {u : ℂ × ℂ | u.1 ∈ region p ∧ pair p u.1 u.2 ∧ u.1.re+δ ≤ u.2.re} := by
  have hb : Continuous (B 1 p) := by
    unfold B
    fun_prop
  have he := isClosed_eq (continuous_snd.mul (hb.comp continuous_fst))
    (continuous_fst.mul (hb.comp continuous_snd))
  have hd := isClosed_le ((Complex.continuous_re.comp continuous_fst).add (continuous_const (y := δ)))
    (Complex.continuous_re.comp continuous_snd)
  exact ((region_closed p).preimage continuous_fst).inter (he.inter hd)

lemma bounded_region (hp : 0 < p) (hp' : p ≤ 1) (M : ℝ) :
    IsCompact {s : ℂ | s ∈ region p ∧ s.re ≤ M} := by
  apply (isCompact_closedBall (0:ℂ) (max 1 M + Real.pi)).of_isClosed_subset
  · exact (region_closed p).inter (isClosed_le Complex.continuous_re continuous_const)
  rintro s ⟨hs, hx⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
  rw [abs_of_nonneg hs.1]
  apply add_le_add _ hs.2.1
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (strip hp hp' hs).2.1,
    hx.trans (le_max_right _ _)⟩

lemma g_continuous (hp : 0 < p) (hp' : p ≤ 1) : ContinuousOn (g p) (region p) := by
  have hb : Continuous (B 1 p) := by
    unfold B
    fun_prop
  exact continuousOn_id.div hb.continuousOn fun _ hs => (strip hp hp' hs).2.2

lemma second_bound (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ)
    (hs : s ∈ region p) (he : pair p s t) (ht : s.re+δ ≤ t.re) :
    ‖t‖ ≤ ‖g p s‖ * Real.exp (2*|(-1:ℝ)|) := by
  have hb := strip hp hp' hs
  have ht' : -1 ≤ t.re := hb.2.1.trans ((le_add_of_nonneg_right hd.le).trans ht)
  have hz : t = g p s * B 1 p t := by
    rw [g, div_mul_eq_mul_div, eq_div_iff hb.2.2]
    exact he
  conv_lhs => rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((square one_pos le_rfl hp hp').bound ht') (norm_nonneg _)

end Compactness

end
end MayerRatios.Switch
