module

public import Entrance.ForwardBins

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {f : ℝ → ℝ} {s u a b : ℝ}

lemma running_le (hu : 0 ≤ u) (h : ∀ t : ℝ, 0 ≤ t → t ≤ u → f t ≤ s) :
    running f u ≤ s := by
  refine csSup_le ((Set.nonempty_Icc.mpr hu).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht.1 ht.2

namespace RegularPath

variable (hf : RegularPath f)
include hf

lemma le_running (ha : 0 ≤ a) (hau : a ≤ u) : f a ≤ running f u :=
  le_csSup (isCompact_Icc.bddAbove_image hf.cont.continuousOn) ⟨a,⟨ha,hau⟩,rfl⟩

lemma running_nonneg (hu : 0 ≤ u) : 0 ≤ running f u := hf.start ▸ hf.le_running le_rfl hu

lemma running_attained (hu : 0 ≤ u) :
    ∃ t ∈ Set.Icc 0 u, f t = running f u := by
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hu)
    hf.cont.continuousOn
  exact ⟨t,ht,le_antisymm (hf.le_running ht.1 ht.2)
    (running_le hu fun x hx hx' => ht' ⟨hx,hx'⟩)⟩

private lemma first_hit (s : ℝ) :
    0 ≤ passage f s ∧ s ≤ f (passage f s) ∧
    ∀ t, 0 ≤ t → s ≤ running f t → passage f s ≤ t := by
  let A := {t : ℝ | 0 ≤ t ∧ s ≤ f t}
  let B := {t : ℝ | 0 ≤ t ∧ s ≤ running f t}
  have ha : A.Nonempty :=
    ((eventually_ge_atTop 0).and (hf.grows.eventually (eventually_ge_atTop s))).exists
  have hc : IsClosed A := isClosed_Ici.inter (isClosed_le continuous_const hf.cont)
  have hl : BddBelow A := ⟨0,fun _ h => h.1⟩
  have hl' : BddBelow B := ⟨0,fun _ h => h.1⟩
  have ha' : sInf A ∈ A := hc.csInf_mem ha hl
  have hb : sInf A ∈ B := ⟨ha'.1,ha'.2.trans (hf.le_running ha'.1 le_rfl)⟩
  have he : passage f s = sInf A := by
    apply le_antisymm (csInf_le hl' hb)
    refine le_csInf (show B.Nonempty from ⟨_,hb⟩) fun t h => ?_
    obtain ⟨u,hu,he⟩ := hf.running_attained h.1
    exact (csInf_le hl (show u ∈ A from ⟨hu.1,h.2.trans_eq he.symm⟩)).trans hu.2
  exact ⟨by rw [he]; exact ha'.1,by rw [he]; exact ha'.2,
    fun t ht h => csInf_le hl' (show t ∈ B from ⟨ht,h⟩)⟩

lemma passage_nonneg (s : ℝ) : 0 ≤ passage f s := (hf.first_hit s).1

lemma passage_le (hu : 0 ≤ u) (hle : s ≤ f u) : passage f s ≤ u :=
  (hf.first_hit s).2.2 _ hu (hle.trans (hf.le_running hu le_rfl))

lemma passage_before (hu : 0 ≤ u) (h : u < passage f s) : f u < s :=
  lt_of_not_ge fun he => (not_le.mpr h) (hf.passage_le hu he)

lemma passage_mono : Monotone (passage f) := by
  intro x y hxy
  exact hf.passage_le (hf.passage_nonneg y) (hxy.trans (hf.first_hit y).2.1)

lemma passage_zero : passage f 0 = 0 :=
  le_antisymm (hf.passage_le le_rfl hf.start.ge) (hf.passage_nonneg 0)

lemma passage_height (hs : 0 ≤ s) : f (passage f s) = s := by
  have h₀ := hf.passage_nonneg s
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc h₀ hf.cont.continuousOn
    (show s ∈ Set.Icc (f 0) (f (passage f s)) from ⟨hf.start.trans_le hs,(hf.first_hit s).2.1⟩)
  exact (congrArg f (le_antisymm (hf.passage_le hu.1 he.ge) hu.2)).trans he

end RegularPath

namespace Excursion

lemma end_running (hf : RegularPath f) (h : Excursion f a b) : running f b = f a := by
  obtain ⟨ha,hab,he,heb,hf'⟩ := h
  have hb := ha.trans hab.le
  refine le_antisymm (running_le hb ?_) (hf.le_running ha hab.le)
  intro t ht htb
  rcases le_or_gt t a with hta|hta
  · exact (hf.le_running ht hta).trans_eq he.symm
  rcases htb.eq_or_lt with rfl|htb
  · exact heb.le
  exact (hf' t ⟨hta,htb⟩).le

lemma level_nonneg (hf : RegularPath f) (h : Excursion f a b) : 0 ≤ f a :=
  (hf.running_nonneg h.1).trans_eq h.2.2.1.symm

private lemma unequal_of_lt {x y : ℝ} (hf : RegularPath f)
    (h : Excursion f a b) (h' : Excursion f x y) (hax : a < x) : f a ≠ f x := by
  intro he
  have he' := h.2.2.1.symm.trans (he.trans (end_running hf h').symm)
  have hx := hf.interior a y h.1 (hax.trans h'.2.1) he' x ⟨hax,h'.2.1⟩
  exact (lt_irrefl _) (hx.trans_eq (h.2.2.1.symm.trans he))

lemma level_injective {x y : ℝ} (hf : RegularPath f) (h : Excursion f a b)
    (h' : Excursion f x y) (he : f a = f x) : a = x := by
  rcases lt_trichotomy a x with hax|hax|hax
  · exact (unequal_of_lt hf h h' hax he).elim
  · exact hax
  exact (unequal_of_lt hf h' h hax he.symm).elim

lemma passage_interval {x y : ℝ} (hf : RegularPath f) (h : Excursion f a b)
    (hx : x ≤ f a) (hy : f a < y) : passage f x ≤ a ∧ b ≤ passage f y := by
  refine ⟨hf.passage_le h.1 hx,le_of_not_gt fun hb => ?_⟩
  have hn := hf.passage_nonneg y
  have hle := (hf.le_running hn hb.le).trans_eq (end_running hf h)
  rw [hf.passage_height ((level_nonneg hf h).trans hy.le)] at hle
  exact not_le.mpr hy hle

end Excursion

end Forward

end Entrance
