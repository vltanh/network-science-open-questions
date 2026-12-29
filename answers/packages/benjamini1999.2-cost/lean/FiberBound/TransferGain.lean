module

public import FiberBound.Quiet
public import FiberBound.Components
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

variable {G V Ω : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def nextVertex (e : G ≃ V) (s : G) : Equiv.Perm V :=
  (e.symm.trans (Equiv.mulRight s)).trans e

lemma next_comm (e : G ≃ V) (s g : G) (v : V) :
    nextVertex e s (move e g v) = move e g (nextVertex e s v) := by
  simp [nextVertex,move,mul_assoc]

/-- An isolated vertex can switch its label to that of a prescribed neighbor. -/
def labelCell (R : V → V → Prop) (T : Equiv.Perm V)
    (C : V → Finset V) (θ : V → ℝ) (v : V) : Finset V :=
  if θ v < 1/2 ∧ induced R (C v) v = 0 then C (T v) else C v

def regroup (R : V → V → Prop) (T : Equiv.Perm V)
    (C : V → Finset V) (θ : V → ℝ) (v : V) :=
  let A := labelCell R T C θ v
  (A ∪ A.map T.symm.toEmbedding).filter fun w => labelCell R T C θ w = A

variable {C : V → Finset V} {T : Equiv.Perm V} {θ : V → ℝ}

lemma cells.mem_regroup (hc : cells C) (v w : V) :
    w ∈ regroup R T C θ v ↔ labelCell R T C θ w = labelCell R T C θ v := by
  rw [regroup,mem_filter,and_iff_right_of_imp]
  intro h
  rw [←h]
  unfold labelCell
  split
  · exact mem_union_right _ (by simpa [mem_map_equiv] using hc.1 (T w))
  · exact mem_union_left _ (hc.1 _)

lemma cells.regroup (hc : cells C) : cells (regroup R T C θ) := by
  refine ⟨fun v => (hc.mem_regroup _ _).mpr rfl,fun v w h => ?_⟩
  ext u
  simp only [hc.mem_regroup] at h ⊢
  rw [h]

lemma regroup_map {C' : V → Finset V} (π : Equiv.Perm V)
    (hp : ∀ v w, R (π v) (π w) ↔ R v w) (ht : ∀ v, T (π v) = π (T v))
    (hc : cells C) (hc' : cells C') (heq : ∀ v, C' (π v) = (C v).map π.toEmbedding)
    (v : V) : regroup R T C' (actOnLabels π θ) (π v) =
      (regroup R T C θ v).map π.toEmbedding := by
  have hl (x : V) : labelCell R T C' (actOnLabels π θ) (π x) =
      (labelCell R T C θ x).map π.toEmbedding := by
    simp only [labelCell,ht,heq,apply_label,induced_map π hp]
    split <;> rfl
  ext w
  obtain ⟨z,rfl⟩ := π.surjective w
  simp only [mem_map_equiv,Equiv.symm_apply_apply,hc.mem_regroup,hc'.mem_regroup,hl]
  exact (Finset.map_injective _).eq_iff

lemma regroup_readable [Countable V] [MeasurableSpace Ω] {F : Ω → V → Finset V}
    (hc : ∀ ω, cells (F ω)) (hr : readable F) (R : V → V → Prop) (T : Equiv.Perm V) :
    readable fun z : Ω × (V → ℝ) => regroup R T (F z.1) z.2 := by
  have hm (v w : V) : Measurable fun z : Ω × (V → ℝ) => w ∈ labelCell R T (F z.1) z.2 v := by
    have h : MeasurableSet {z : Ω × (V → ℝ) |
        z.2 v < 1/2 ∧ induced R (F z.1 v) v = 0} := by
      exact (measurableSet_lt ((measurable_pi_apply v).comp measurable_snd) measurable_const).inter
        ((hr v {K | induced R K v = 0}).preimage measurable_fst)
    have hf : Measurable (@Prod.fst Ω (V → ℝ)) := measurable_fst
    have h₁ := (readable_mem hr (T v) w).comp hf
    have h₂ := (readable_mem hr v w).comp hf
    have h' : (fun z : Ω × (V → ℝ) => w ∈ labelCell R T (F z.1) z.2 v) =
        fun z => if z.2 v < 1/2 ∧ induced R (F z.1 v) v = 0 then
          w ∈ F z.1 (T v) else w ∈ F z.1 v := by
      funext z
      unfold labelCell
      split <;> rfl
    rw [h']
    exact Measurable.ite h h₁ h₂
  refine readable_of_mem fun v w => ?_
  have heq : (fun z : Ω × (V → ℝ) => w ∈ regroup R T (F z.1) z.2 v) =
      fun z => ∀ t, t ∈ labelCell R T (F z.1) z.2 w ↔ t ∈ labelCell R T (F z.1) z.2 v := by
    ext z
    rw [(hc z.1).mem_regroup]
    exact ⟨fun h _ => by rw [h],Finset.ext⟩
  rw [heq]
  exact Measurable.forall fun t => (hm w t).iff (hm v t)

lemma internal_label (v w : V) (h : R v w) (hw : w ∈ C v) : labelCell R T C θ v = C v := by
  have hp : 0 < induced R (C v) v := by
    unfold induced
    exact_mod_cast card_pos.mpr (show ((C v).filter (R v)).Nonempty from
      ⟨w,mem_filter.mpr ⟨hw,h⟩⟩)
  simp [labelCell,hp.ne']

lemma regroup_mono (he : cayley R e S) (hc : cells C) (v : V) :
    induced R (C v) v ≤ induced R (regroup R T C θ v) v := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hw,h⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨(hc.mem_regroup v w).mpr ?_,h⟩
  rw [internal_label v w h hw, internal_label w v (he.symmetric h) ((hc.mem_iff _ _).mp hw),
    hc.2 _ _ hw]

lemma regroup_gains (he : cayley R e S) {s : G} (hs : s ∈ S) {K : Finset V} (hK : K.Nonempty)
    {r : ℝ} {ω : G → ℝ} (h : ω ∈ quietRoot e K S r)
    (hθ : θ ∈ favorable (e 1) (e s)) :
    induced R (sample e K ω (e 1)) (e 1) + 1 ≤
      induced R (regroup R (nextVertex e s) (sample e K ω) θ (e 1)) (e 1) := by
  have h₁ : induced R (sample e K ω (e 1)) (e 1) = 0 := by
    rw [he.degree]
    exact sum_eq_zero fun t ht => by simp [quietRoot_excludes hK h ht]
  rw [h₁,zero_add]
  have hadj : R (e 1) (e s) := (he.2.2.2 _ _).mpr (by simpa)
  have hm : e s ∈ regroup R (nextVertex e s) (sample e K ω) θ (e 1) := by
    rw [(sample_cells e hK ω).mem_regroup]
    simp only [labelCell,(favorable_mem hθ).2,false_and,ite_false,
      ite_eq_left (And.intro (favorable_mem hθ).1 h₁)]
    simp [nextVertex]
  apply Nat.one_le_cast.mpr
  apply card_pos.mpr
  exact ⟨_,mem_filter.mpr ⟨hm,hadj⟩⟩

lemma regroup_law [Countable V] (he : cayley R e S) {s : G} (hs : s ∈ S)
    {K : Finset V} (hK : K.Nonempty) (r : ℝ) :
    ∃ c ∈ lawScores R e, (∫ ω, induced R (sample e K ω (e 1)) (e 1) ∂priorities G) +
      (priorities G).real (quietRoot e K S r) / 4 ≤ c := by
  let Z := (G → ℝ) × (V → ℝ)
  let μ := (priorities G).prod (priorities V)
  let C (z : Z) := sample e K z.1
  let A (z : Z) := regroup R (nextVertex e s) (C z) z.2
  have hc (z : Z) : cells (C z) := sample_cells e hK z.1
  have ha (z : Z) : cells (A z) := (hc z).regroup
  have hr : readable A := regroup_readable (sample_cells e hK) (sample_readable e hK) R _
  refine ⟨_,⟨Z,inferInstance,μ,A,inferInstance,ha,hr,?_,rfl⟩,?_⟩
  · intro g
    refine ⟨(actOnLabels (Equiv.mulLeft g)).prodCongr (actOnLabels (move e g)),
      (priority_move _).prod (priority_move _),?_⟩
    intro z v
    exact regroup_map _ (he.move_iff g) (next_comm e s g) (hc z) (sample_cells e hK _)
      (sample_equiv e hK g z.1) v
  · let E := quietRoot e K S r ×ˢ favorable (e 1) (e s)
    have hm : MeasurableSet E := (quietRoot_measurable _ _ _ _).prod (favorable_measurable _ _)
    have hne : e 1 ≠ e s := fun h => he.1 ((e.injective h).symm ▸ hs)
    have hp : μ.real E = (priorities G).real (quietRoot e K S r) / 4 := by
      rw [measureReal_prod_prod,favorable_prob _ _ hne]
      ring
    have hr' : readable C := fun v B => ((sample_readable e hK) v B).preimage measurable_fst
    let f (z : Z) := induced R (C z (e 1)) (e 1)
    let g (z : Z) := induced R (A z (e 1)) (e 1)
    have hf : Integrable f μ := hr'.int (e 1) (fun K => induced R K (e 1)) _
      (fun _ => he.bound _ _)
    have hg : Integrable g μ := hr.int (e 1) (fun K => induced R K (e 1)) _
      (fun _ => he.bound _ _)
    have hi : Integrable (E.indicator (1 : Z → ℝ)) μ := (integrable_const _).indicator hm
    have hf' : (∫ z, f z ∂μ) = ∫ ω, induced R (sample e K ω (e 1)) (e 1) ∂priorities G := by
      simpa only [probReal_univ,one_smul] using integral_fun_fst (ν := priorities V)
        (μ := priorities G) (fun ω => induced R (sample e K ω (e 1)) (e 1))
    rw [← hf',← hp,← integral_indicator_one hm,← integral_add hf hi]
    refine integral_mono (hf.add hi) hg fun z => ?_
    by_cases h : z ∈ E
    · simpa only [Set.indicator_of_mem h,Pi.one_apply] using
        regroup_gains he hs hK h.1 h.2
    · rw [Set.indicator_of_notMem h,add_zero]
      exact regroup_mono he (hc z) _

end FiberBound
