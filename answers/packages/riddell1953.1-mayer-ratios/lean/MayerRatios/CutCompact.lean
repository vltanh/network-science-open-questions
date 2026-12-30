module

public import MayerRatios.CutCompactTilt

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

open Metric

namespace Compactness

private lemma numerator_ne (κ : Fluid) (hs : |s.im| < Real.pi) : κ.β s ≠ 0 := by
  have hn {w : ℂ} (hw : w.im ≤ 0) (hp : -w.im < Real.pi) : κ.β w ≠ 0 := by
    rw [κ.numerator]
    exact Curve.F_ne κ.law (by simpa using And.intro hw hp)
  rcases le_total s.im 0 with h | h
  · exact hn h ((neg_le_abs _).trans_lt hs)
  intro hb
  apply hn (w := conj s) (by simpa using h) (by simpa using (le_abs_self s.im).trans_lt hs)
  rw [← Concave.reflect,hb,map_zero]

private lemma side_closed (hc : CurveData κ u) (M : ℝ) :
    IsClosed {s : ℂ | s ∈ closedSide u ∧ s.re ≤ M} := by
  obtain ⟨b,hb,hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hc.limit.eventually (eventually_lt_atBot (-M)))
  have h : {s : ℂ | s ∈ closedSide u ∧ s.re ≤ M} =
      {s : ℂ | (|s.im| ≤ b ∧ -s.re ≤ u |s.im|) ∧ s.re ≤ M} := by
    ext s
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      refine ⟨⟨?_,h₂⟩,h₃⟩
      by_contra! hy
      exact (hu (show |s.im| ∈ Set.Ioo b Real.pi from ⟨hy,h₁⟩)).not_ge
        ((neg_le_neg h₃).trans h₂)
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨h₁.trans_lt hb,h₂⟩,h₃⟩
  rw [h]
  have h₁ : IsClosed {s : ℂ | |s.im| ≤ b} :=
    isClosed_le Complex.continuous_im.abs continuous_const
  have h₂ : ContinuousOn (fun s : ℂ => u |s.im|) {s : ℂ | |s.im| ≤ b} :=
    hc.cont.comp Complex.continuous_im.abs.continuousOn
      (fun s hs => ⟨abs_nonneg _,lt_of_le_of_lt hs hb⟩)
  exact (h₁.isClosed_le Complex.continuous_re.neg.continuousOn h₂).inter
    (isClosed_le Complex.continuous_re continuous_const)

lemma side_compact (hc : CurveData κ u) (M : ℝ) :
    IsCompact {s : ℂ | s ∈ closedSide u ∧ s.re ≤ M} := by
  obtain ⟨B,hB⟩ := Curve.horizontal_bound hc.cont hc.limit
  apply (isCompact_closedBall (0:ℂ) (max B M + Real.pi)).of_isClosed_subset (side_closed hc M)
  rintro s ⟨⟨hy,hu⟩,hx⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add ?_ hy.le)
  have hb := hu.trans (hB _ ⟨abs_nonneg _,hy⟩).le
  rw [abs_le]
  exact ⟨neg_le.mp (hb.trans (le_max_left _ _)),hx.trans (le_max_right _ _)⟩

lemma second_bound (hc : CurveData κ u) (hd : 0 < d) (M : ℝ) :
    ∃ C : ℝ, ∀ s t, s ∈ closedSide u → s.re ≤ M → same κ s t → s.re+d ≤ t.re → ‖t‖ ≤ C := by
  have hb : Continuous κ.β := continuous_iff_continuousAt.mpr fun w => (κ.analytic w).continuousAt
  have hm : Continuous (fun s : ℂ => κ.major s.re) := by
    unfold Fluid.major
    fun_prop
  have hg : ContinuousOn (activity κ) {s : ℂ | s ∈ closedSide u ∧ s.re ≤ M} :=
    continuousOn_id.div hb.continuousOn (fun _ hs => numerator_ne κ hs.1.1)
  obtain ⟨C,hC⟩ := (side_compact hc M).exists_bound_of_continuousOn
    (hg.norm.mul hm.continuousOn)
  refine ⟨C,?_⟩
  intro s t hs hx he ht
  have ht' := (same_iff (numerator_ne κ hs.1)).mp he
  rw [Fluid.H,sub_eq_zero] at ht'
  calc
    _ = ‖activity κ s‖ * ‖κ.β t‖ := by rw [← norm_mul,← ht']
    _ ≤ ‖activity κ s‖ * κ.major s.re := mul_le_mul_of_nonneg_left
      ((κ.norm t).trans (κ.major_anti ((le_add_of_nonneg_right hd.le).trans ht))) (norm_nonneg _)
    _ ≤ C := (Real.le_norm_self _).trans (hC s ⟨hs,hx⟩)

lemma constraints_closed (κ : Fluid) (d : ℝ) :
    IsClosed {w : ℂ × ℂ | same κ w.1 w.2 ∧ w.1.re+d ≤ w.2.re} := by
  have hb : Continuous κ.β := continuous_iff_continuousAt.mpr fun w => (κ.analytic w).continuousAt
  exact (isClosed_eq (continuous_snd.mul (hb.comp continuous_fst))
    (continuous_fst.mul (hb.comp continuous_snd))).inter
    (isClosed_le ((Complex.continuous_re.comp continuous_fst).add continuous_const)
      (Complex.continuous_re.comp continuous_snd))

end Compactness

open Compactness

/-- A fixed positive gain confines the characteristic roots to a compact set. -/
theorem compactPairs (hc : CurveData κ u) (hd : 0 < d) :
    IsCompact {w : ℂ × ℂ | w.1 ∈ closedSide u ∧ same κ w.1 w.2 ∧ w.1.re + d ≤ w.2.re} := by
  obtain ⟨M,hM⟩ := first_bound κ hd
  obtain ⟨C,hC⟩ := second_bound hc hd M
  have hk := (side_compact hc M).prod (isCompact_closedBall (0:ℂ) C)
  convert hk.inter_right (constraints_closed κ d) using 1
  ext ⟨s,t⟩
  constructor
  · rintro ⟨hs,he,ht⟩
    have hx := hM s t hs.1 he ht
    exact ⟨⟨⟨hs,hx⟩,mem_closedBall_zero_iff.mpr (hC s t hs hx he ht)⟩,he,ht⟩
  · rintro ⟨⟨⟨hs,_⟩,_⟩,he,ht⟩
    exact ⟨hs,he,ht⟩

end
end MayerRatios.Cut
