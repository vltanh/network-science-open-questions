module

public import Entrance.ForwardPassage

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {f : ℝ → ℝ} {T : ℝ} {k i : ℕ}

def increment (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :=
  step (fun j => passage f (levels T k j))

lemma increment_eq (hf : RegularPath f) (T : ℝ) (j : Fin k) :
    increment f T k j = passage f (levels T k j) - passage f (lower T k j) :=
  step_eq T k (passage f) hf.passage_zero j

lemma increment_nonneg (hf : RegularPath f) (hT : 0 < T) (j : Fin k) :
    0 ≤ increment f T k j := by
  rw [increment_eq hf]
  refine sub_nonneg.mpr (hf.passage_mono ?_)
  rw [levels_eq]
  exact le_add_of_nonneg_right (by positivity)

lemma sample_rank_limit {T : ℕ → ℝ} {k : ℕ → ℕ} {z : MassSpace}
    (h : Tendsto (fun n => sample (T n) (k n) (passage f)) atTop (𝓝 z)) (i : ℕ) :
    Tendsto (fun n => ranked (increment f (T n) (k n)) i) atTop (𝓝 (z i)) := by
  simpa only [sample,sorted_apply,increment] using coordinate_convergence h i

structure Segment (f : ℝ → ℝ) (s δ a b : ℝ) : Prop where
  start : 0 ≤ a
  length : s < b-a
  rise : f b - f a = δ
  before : ∀ t, 0 ≤ t → t < b → f t < f b

variable {s : ℝ}

lemma increment_segment (hf : RegularPath f) (hT : 0 < T) (j : Fin k)
    (h : s < increment f T k j) :
    Segment f s (T/k) (passage f (lower T k j)) (passage f (levels T k j)) := by
  have hl := lower_nonneg hT j
  have hu : 0 ≤ levels T k j := by rw [levels_eq]; positivity
  refine ⟨hf.passage_nonneg _,by rwa [increment_eq hf] at h,?_,?_⟩
  · rw [hf.passage_height hu,hf.passage_height hl,levels_eq,add_sub_cancel_left]
  intro t ht htb
  rw [hf.passage_height hu]
  exact hf.passage_before ht htb

lemma segment_bound (hf : RegularPath f) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ a b : ℝ), δ ≤ 1 → Segment f s δ a b → b ≤ C := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((hf.spread s hs).eventually (eventually_ge_atTop 1))
  obtain ⟨C,hC,hfC⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hf.grows.eventually (eventually_ge_atTop (running f U+1)))).exists
  refine ⟨C,hC,?_⟩
  intro δ a b hδ h
  have ha : a ≤ U := by
    by_contra! h'
    have h₁ := hU a h'.le
    have h₂ := h.before (a+s) (add_nonneg h.start hs.le) (by linarith [h.length])
    linarith only [h₁,h₂,hδ,h.rise]
  by_contra! h'
  linarith only [hfC,h.before C hC h',hf.le_running h.start ha,h.rise,hδ]

lemma segment_limit (hf : RegularPath f) (hs : 0 < s)
    {δ x y : ℕ → ℝ} {a b : ℝ} (hm : Tendsto δ atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ᶠ n in atTop, Segment f s (δ n) (x n) (y n)) :
    Excursion f a b ∧ s ≤ b-a := by
  have ha := ge_of_tendsto hx (h.mono fun _ hi => hi.start)
  have hlen := ge_of_tendsto (hy.sub hx) (h.mono fun _ hi => hi.length.le)
  have hab : a < b := by linarith
  have hfy := (hf.cont.tendsto b).comp hy
  have hfx := (hf.cont.tendsto a).comp hx
  have he : f b = f a := sub_eq_zero.mp (tendsto_nhds_unique (hfy.sub hfx)
    (hm.congr' (h.mono fun _ hi => hi.rise.symm)))
  have hb : 0 ≤ b := ha.trans hab.le
  have hr : running f b = f b := by
    refine le_antisymm (running_le hb ?_) (hf.le_running hb le_rfl)
    intro t ht htb
    rcases htb.eq_or_lt with rfl|htb
    · exact le_rfl
    refine ge_of_tendsto hfy ?_
    filter_upwards [h,hy.eventually_const_lt htb] with n hn hn'
    exact (hn.before t ht hn').le
  have hr' : running f a = f a := by
    refine le_antisymm (running_le ha ?_) (hf.le_running ha le_rfl)
    intro t ht hta
    exact (hf.le_running ht (hta.trans hab.le)).trans_eq (hr.trans he)
  refine ⟨⟨ha,hab,hr'.symm,he,?_⟩,hlen⟩
  intro t ht
  exact (hf.interior a b ha hab (hr'.trans (hr.trans he).symm) t ht).trans_eq hr'

abbrev Times (l : ℕ) := (Fin l → ℝ) × (Fin l → ℝ)

def separated (f : ℝ → ℝ) (s δ : ℝ) (w : Times i) :=
  (∀ j, Segment f s δ (w.1 j) (w.2 j)) ∧
  ∀ j l, j ≠ l → s ≤ |w.1 j - w.1 l|

lemma large_increments (hf : RegularPath f) (hs : 0 < s) (hT : 0 < T)
    (h : s < ranked (increment f T k) i) :
    ∃ w : Times (i+1), separated f s (T/k) w := by
  obtain ⟨e,he,he'⟩ := (ranked_above _ _ _ hs.le).mp h
  let x := fun j => passage f (lower T k (e j))
  let y := fun j => passage f (levels T k (e j))
  have hw (j) : Segment f s (T/k) (x j) (y j) := increment_segment hf hT _ (he' j)
  have hxy (j l) (hjl : e j < e l) : s ≤ x l - x j :=
    (hw j).length.le.trans (sub_le_sub_right (hf.passage_mono (level_order hT hjl)) _)
  refine ⟨(x,y),hw,fun j l hjl => ?_⟩
  change s ≤ |x j-x l|
  rcases lt_or_gt_of_ne (he.ne hjl) with hlt|hgt
  · rw [abs_sub_comm]
    exact (hxy _ _ hlt).trans (le_abs_self _)
  exact (hxy _ _ hgt).trans (le_abs_self _)

end Forward

end Entrance
