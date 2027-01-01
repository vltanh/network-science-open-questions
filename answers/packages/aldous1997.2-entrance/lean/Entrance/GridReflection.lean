module

public import Entrance.DriftedNormal

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

variable {D : Finset ℝ} {J : Set ℝ}

/-- Time of the first strict crossing on a finite set, with fallback to the last time. -/
def first (X : ℝ → ℝ) (z u : ℝ) (D : Finset ℝ) :=
  if h : (D.filter (fun w => z < X w)).Nonempty then
    (D.filter (fun w => z < X w)).min' h else u

theorem first_hit {X : ℝ → ℝ} (h : ∃ w ∈ D, z < X w) :
    first X z u D ∈ D ∧ z < X (first X z u D) ∧
      ∀ w ∈ D, z < X w → first X z u D ≤ w := by
  have hd : (D.filter (fun w => z < X w)).Nonempty := filter_nonempty_iff.mpr h
  rw [first, dite_eq_left hd]
  obtain ⟨hm, hx⟩ := mem_filter.mp (min'_mem _ hd)
  exact ⟨hm, hx, fun w hw h => min'_le _ w (mem_filter.mpr ⟨hw,h⟩)⟩

theorem first_miss {X : ℝ → ℝ} (h : ¬ ∃ w ∈ D, z < X w) : first X z u D = u :=
  dite_eq_right (mt filter_nonempty_iff.mp h)

def onGrid (X : Ω → ℝ → ℝ) (z u a : ℝ) (J : Set ℝ) (D : Finset ℝ) (ω : Ω) :=
  balance a J (X ω u - X ω (first (X ω) z u D))

omit [MeasurableSpace Ω] in
theorem insert_grid (hpos : J ⊆ Set.Ioi 0) (X : Ω → ℝ → ℝ) (z u a : ℝ)
    (hD : ∀ w ∈ D, w < v) :
    onGrid X z u a J (insert v D) = onGrid X z u a J D +
      ({ω | z < X ω v} \ hits X z D).indicator
        (balance a J ∘ fun ω => X ω u - X ω v) := by
  ext ω
  by_cases h : ∃ w ∈ D, z < X ω w
  · have h' : ∃ w ∈ insert v D, z < X ω w := by
      obtain ⟨w, hw, hx⟩ := h
      exact ⟨w, mem_insert_of_mem hw, hx⟩
    obtain ⟨h₁, h₂, h₃⟩ := first_hit (u := u) h
    obtain ⟨g₁, g₂, g₃⟩ := first_hit (u := u) h'
    have he : first (X ω) z u (insert v D) = first (X ω) z u D := by
      refine le_antisymm (g₃ _ (mem_insert_of_mem h₁) h₂) ?_
      rcases mem_insert.mp g₁ with hh | hh
      · rw [hh]; exact (hD _ h₁).le
      · exact h₃ _ hh g₂
    have hn : ω ∉ {ω | z < X ω v} \ hits X z D := fun ha => ha.2 h
    rw [Pi.add_apply, Set.indicator_of_notMem hn, add_zero]
    simp only [onGrid, he]
  · have he : onGrid X z u a J D ω = 0 := by
      rw [onGrid, first_miss h, sub_self, balance_zero hpos]
    rw [Pi.add_apply, he, zero_add]
    by_cases hx : z < X ω v
    · rw [Set.indicator_of_mem (show ω ∈ {ω | z < X ω v} \ hits X z D from ⟨hx,h⟩)]
      have h' : ∃ w ∈ insert v D, z < X ω w := ⟨v, mem_insert_self _ _, hx⟩
      have hh := first_hit (u := u) h'
      have hv : first (X ω) z u (insert v D) = v :=
        (mem_insert.mp hh.1).resolve_right (fun hm => h ⟨_,hm,hh.2.1⟩)
      simp only [onGrid, hv, Function.comp_apply]
    · have h' : ¬ ∃ w ∈ insert v D, z < X ω w := by simpa [hx] using h
      rw [Set.indicator_of_notMem (show ω ∉ {ω | z < X ω v} \ hits X z D from fun hm => hx hm.1), onGrid, first_miss h',
        sub_self, balance_zero hpos]

theorem inc_indep [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (hv : 0 ≤ v)
    (hvu : v ≤ u) (a : ℝ) :
    IndepFun (fun ω => line B a ω u - line B a ω v) (past B v) μ := by
  have he : (fun ω => line B a ω u - line B a ω v) =
      (fun x => -x - a*(u-v)) ∘ (fun ω => B ω u - B ω v) := by
    ext
    simp only [Function.comp_apply, line]
    ring
  rw [he]
  exact (independent_increment h hv hvu).comp (by fun_prop) measurable_fst

omit [MeasurableSpace Ω] in
theorem new_event (B : Ω → ℝ → ℝ) (a z : ℝ) (hv : 0 ≤ v)
    (hD : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) v) :
    ∃ S : Set (ℝ → ℝ), MeasurableSet S ∧
      {ω | z < line B a ω v} \ hits (line B a) z D = (past B v) ⁻¹' S := by
  refine ⟨{x | z < line id a x v} \ hits (line id a) z D, ?_, ?_⟩
  · refine MeasurableSet.diff (measurableSet_lt measurable_const ?_) (measurable_hits D ?_)
    · exact (measurable_pi_apply _).neg.sub measurable_const
    · intro w _
      exact (measurable_pi_apply _).neg.sub measurable_const
  · ext ω
    simp only [Set.mem_sdiff, Set.mem_preimage, hits,
      Set.mem_ofPred_eq, line, past, id_eq, min_self, max_eq_right hv]
    apply and_congr_right
    intro _
    apply not_congr
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    rw [min_eq_right (hD w hw).2, max_eq_right (hD w hw).1]

theorem finite_balance [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    (hJ : MeasurableSet J) (hpos : J ⊆ Set.Ioi 0) (a z : ℝ)
    (hD : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) u) :
    Integrable (onGrid (line B a) z u a J D) μ ∧
      (∫ ω, onGrid (line B a) z u a J D ω ∂μ) = 0 := by
  induction D using Finset.induction_on_max with
  | empty =>
    have he : onGrid (line B a) z u a J ∅ = (fun _ => 0) := by
      ext
      simp [onGrid, first, balance_zero hpos]
    rw [he]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | @insert v D hd ih =>
    obtain ⟨hv,hvu⟩ := hD v (mem_insert_self _ _)
    obtain ⟨hi,hi'⟩ := ih fun w hw => hD w (mem_insert_of_mem hw)
    obtain ⟨S,hS,he⟩ := new_event (D := D) B a z hv fun w hw =>
      ⟨(hD w (mem_insert_of_mem hw)).1,(hd w hw).le⟩
    have hp := past_measurable h.measurableB v
    have ht := hp hS
    obtain ⟨hg, hz⟩ := balance_increment h hJ a hv hvu
    have hm : Measurable (balance a J ∘ fun ω => line B a ω u - line B a ω v) :=
      (balance_meas hJ a).comp ((line_meas h a u).sub (line_meas h a v))
    have hind := (inc_indep h hv hvu a).comp (balance_meas hJ a) measurable_id
    rw [insert_grid hpos _ _ _ _ hd, he]
    refine ⟨hi.add (hg.indicator ht), ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hi (hg.indicator ht), hi', integral_indicator ht,
      independent_integral hm hp hind hS, hz, zero_mul, add_zero]

end Wiener
end Entrance
