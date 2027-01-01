module

public import Entrance.InverseGrowth
public import Entrance.Curve

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open Driver Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {t u s : ℝ}

variable {f : ℝ → ℝ} {a b : ℝ}

theorem running_bdd (hc : Continuous f) (u : ℝ) :
    BddAbove (f '' Set.Icc 0 u) := isCompact_Icc.bddAbove_image hc.continuousOn

theorem running_upper (hc : Continuous f) (ha : 0 ≤ a) (hab : a ≤ b) :
    f a ≤ running f b := le_csSup (running_bdd hc b) ⟨_,⟨ha,hab⟩,rfl⟩

theorem running_mono (hc : Continuous f) (ha : 0 ≤ a) (hab : a ≤ b) :
    running f a ≤ running f b :=
  csSup_le_csSup (running_bdd hc b) ((Set.nonempty_Icc.mpr ha).image _)
    (Set.image_mono (Set.Icc_subset_Icc_right hab))

theorem passage_iff (hc : Continuous f) (hg : Tendsto f atTop atTop)
    (s : ℝ) (hu : 0 ≤ u) :
    passage f s ≤ u ↔ s ≤ running f u := by
  let A := {v | 0 ≤ v ∧ s ≤ f v}
  let D := {v | 0 ≤ v ∧ s ≤ running f v}
  have ha : A.Nonempty := by
    obtain ⟨v,hv,hvs⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hg.eventually (eventually_ge_atTop s))).exists
    exact ⟨v,hv,hvs⟩
  have hA : IsClosed A := isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hi := hA.isLeast_csInf ha ⟨0,fun _ hz => hz.1⟩
  have hD : IsLeast D (sInf A) := by
    refine ⟨⟨hi.1.1,hi.1.2.trans (running_upper hc hi.1.1 le_rfl)⟩,?_⟩
    intro v hv
    have he : running f v ∈ f '' Set.Icc 0 v :=
      (isCompact_Icc.image hc).sSup_mem ((Set.nonempty_Icc.mpr hv.1).image _)
    obtain ⟨w,hw,he⟩ := he
    exact (hi.2 (show w ∈ A from ⟨hw.1,he.symm ▸ hv.2⟩)).trans hw.2
  change sInf D ≤ u ↔ _
  rw [hD.csInf_eq]
  exact ⟨fun hz => hD.1.2.trans (running_mono hc hi.1.1 hz), fun hz => hD.2 ⟨hu,hz⟩⟩

def reachable (f : ℝ → ℝ) (s : ℝ) :=
  ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ s ≤ running f q

theorem below_iff (hc : Continuous f) (s u : ℝ) :
    passage f s < u ↔ (¬reachable f s ∧ 0 < u) ∨
      ∃ q : ℚ, (q:ℝ) < u ∧ 0 ≤ (q:ℝ) ∧ s ≤ running f q := by
  let D := {v | 0 ≤ v ∧ s ≤ running f v}
  have he : reachable f s ↔ D.Nonempty := by
    constructor
    · rintro ⟨q,hq,hq'⟩
      exact ⟨q,hq,hq'⟩
    · rintro ⟨v,hv,hv'⟩
      obtain ⟨q,hq,_⟩ := exists_rat_btwn (show v < v+1 by linarith)
      exact ⟨q,hv.trans hq.le,hv'.trans (running_mono hc hv hq.le)⟩
  change sInf D < u ↔ _
  rw [he]
  by_cases hn : D.Nonempty
  · rw [or_iff_right (fun h => h.1 hn)]
    constructor
    · intro h
      obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt hn h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hv'
      exact ⟨q,hq',hv.1.trans hq.le,hv.2.trans (running_mono hc hv.1 hq.le)⟩
    · rintro ⟨q,hq,hq',hq''⟩
      exact (csInf_le (s := D) ⟨0,fun _ hz => hz.1⟩ ⟨hq',hq''⟩).trans_lt hq
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty]
    exact ⟨fun h => Or.inl ⟨Set.not_nonempty_empty,h⟩, fun h => h.elim And.right
      (fun ⟨_,hq,hq',_⟩ => hq'.trans_lt hq)⟩

omit [IsProbabilityMeasure μ] in
theorem inverse_meas {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} (h : DriverLaw μ B T c) (t s : ℝ) :
    Measurable (fun ω => passage (basePath B t ω) s) := by
  have hc : ∀ ω, Continuous (basePath B t ω) := by
    intro ω
    have := h.continuousB ω
    unfold basePath
    fun_prop
  have hq : ∀ q : ℚ, MeasurableSet {ω | 0 ≤ (q:ℝ) ∧ s ≤ running (basePath B t ω) q} := by
    intro q
    by_cases hq : 0 ≤ (q:ℝ)
    · simp only [hq, true_and]
      exact measurableSet_le measurable_const (base_meas h t hq)
    · simp [hq]
  have hr : MeasurableSet {ω | reachable (basePath B t ω) s} := by
    unfold reachable
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hq
  apply measurable_of_Iio
  intro u
  change MeasurableSet {ω | passage (basePath B t ω) s < u}
  simp_rw [below_iff (hc _) s u, Set.ofPred_or, Set.ofPred_exists]
  exact (hr.compl.inter (MeasurableSet.const _)).union (MeasurableSet.iUnion fun q =>
    (MeasurableSet.const _).inter (hq q))

end Inverse

end Forward
end Entrance
