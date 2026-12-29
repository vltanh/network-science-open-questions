module

public import FiberBound.General
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory
variable {V : Type}

/-- Independent priorities on all translates. -/
def priorities (V : Type) : Measure (V → ℝ) :=
  Measure.infinitePi fun _ : V => volume.restrict (Set.Icc (0:ℝ) 1)

instance priority_prob (V : Type) : IsProbabilityMeasure (priorities V) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩
  unfold priorities
  infer_instance

def actOnLabels (e : Equiv.Perm V) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e

lemma priority_move (e : Equiv.Perm V) :
    MeasurePreserving (actOnLabels e) (priorities V) (priorities V) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩
  exact ⟨(actOnLabels e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : V => volume.restrict (Set.Icc (0:ℝ) 1)) e⟩

@[simp] lemma apply_label (e : Equiv.Perm V) (ω : V → ℝ) (i : V) :
    actOnLabels e ω (e i) = ω i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e ω i

lemma no_ties {i j : V} (h : i ≠ j) : ∀ᵐ ω ∂priorities V, ω i ≠ ω j := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let : IsProbabilityMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩
  have hp : (priorities V).map (fun ω => (ω i,ω j)) = μ.prod μ :=
    Measure.infinitePi_map_eval_prod (P := fun _ : V => μ) h
  rw [ae_iff]
  simp only [not_not]
  have hh : (fun ω : V → ℝ => (ω i,ω j)) ⁻¹' Set.diagonal ℝ = {ω | ω i = ω j} := by
    ext; simp
  rw [← hh,← Measure.map_apply (by fun_prop) measurableSet_diagonal,hp,
    Measure.prod_apply measurableSet_diagonal]
  have hpre (x : ℝ) : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by ext; simp [eq_comm]
  simp [hpre]

/-- Retain all minimizers. This defines equivariant cells even for tied priorities. -/
def picked (A : Finset V) (ω : V → ℝ) :=
  A.filter fun i => ∀ j ∈ A, ω i ≤ ω j

@[simp] lemma mem_picked {A : Finset V} {ω : V → ℝ} {i : V} :
    i ∈ picked A ω ↔ i ∈ A ∧ ∀ j ∈ A, ω i ≤ ω j := mem_filter

lemma picked_nonempty {A : Finset V} (ha : A.Nonempty) (ω : V → ℝ) :
    (picked A ω).Nonempty := by
  obtain ⟨i,hi,hm⟩ := exists_min_image A ω ha
  exact ⟨i,mem_picked.mpr ⟨hi,hm⟩⟩

lemma picked_map (A : Finset V) (ω : V → ℝ) (e : Equiv.Perm V) :
    picked (A.map e.toEmbedding) (actOnLabels e ω) = (picked A ω).map e.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp only [mem_picked, mem_map_equiv, Equiv.symm_apply_apply,apply_label]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h k hk
    simpa using h (e k) (by simp [hk])
  · intro h k hk
    obtain ⟨l,rfl⟩ := e.surjective k
    simp only [apply_label]
    exact h l (by simpa using hk)

lemma ae_picked {A : Finset V} (ha : A.Nonempty) :
    ∀ᵐ ω ∂priorities V, ∃ i ∈ A, picked A ω = {i} := by
  have hp : ∀ᵐ ω ∂priorities V, ∀ i : A, ∀ j : A, i.val ≠ j.val → ω i ≠ ω j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i.val = j.val
    · exact .of_forall fun _ h' => (h' h).elim
    · exact (no_ties h).mono fun _ hh _ => hh
  filter_upwards [hp] with ω hω
  obtain ⟨i,hi⟩ := picked_nonempty ha ω
  have hi' := (mem_picked.mp hi).1
  refine ⟨i,hi',?_⟩
  ext j
  rw [mem_singleton]
  refine ⟨fun hj => ?_,fun h => h.symm ▸ hi⟩
  have hj' := (mem_picked.mp hj).1
  by_contra hne
  exact hω ⟨j,hj'⟩ ⟨i,hi'⟩ hne
    (le_antisymm ((mem_picked.mp hj).2 _ hi') ((mem_picked.mp hi).2 _ hj'))

lemma measurable_all {Ω : Type} [MeasurableSpace Ω] (A : Finset V)
    (p : Ω → V → Prop) (hp : ∀ i, Measurable fun ω => p ω i) :
    Measurable fun ω => ∀ i ∈ A, p ω i := by
  have e : (fun ω => ∀ i ∈ A, p ω i) = fun ω => ∀ i : A, p ω i := by
    ext; simp
  rw [e]
  exact Measurable.forall fun i => hp _

lemma measurable_pick_mem (A : Finset V) (i : V) :
    Measurable fun ω : V → ℝ => i ∈ picked A ω := by
  simp only [mem_picked]
  exact measurable_const.and (measurable_all A _ fun j => measurableSet_setOfPred.mp
    (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)))

lemma bounded_eq {Ω : Type} [MeasurableSpace Ω] (A : Finset V) (f g : Ω → Finset V)
    (hsub : ∀ ω, f ω ⊆ A ∧ g ω ⊆ A) (hf : ∀ i, Measurable fun ω => i ∈ f ω)
    (hg : ∀ i, Measurable fun ω => i ∈ g ω) :
    Measurable fun ω => f ω = g ω := by
  have he : (fun ω => f ω = g ω) = fun ω => ∀ i ∈ A, i ∈ f ω ↔ i ∈ g ω := by
    ext ω
    exact ⟨fun h => by simp [h],fun h => Finset.ext fun i =>
      ⟨fun hi => (h i ((hsub ω).1 hi)).mp hi, fun hi => (h i ((hsub ω).2 hi)).mpr hi⟩⟩
  rw [he]
  exact measurable_all A _ fun i => (hf i).iff (hg i)

def wins (A : Finset V) (v : V) (ω : V → ℝ) : ℝ :=
  if picked A ω = {v} then 1 else 0

lemma wins_int (A : Finset V) (v : V) : Integrable (wins A v) (priorities V) := by
  have hm : Measurable (fun ω => picked A ω = {v}) := by
    refine bounded_eq (insert v A) _ _ ?_ (measurable_pick_mem A) (fun _ => measurable_const)
    intro ω
    exact ⟨fun i hi => mem_insert_of_mem (mem_picked.mp hi).1, by simp⟩
  have hs : Measurable (wins A v) :=
    Measurable.ite (measurableSet_setOfPred.mpr hm) measurable_const measurable_const
  refine Integrable.of_bound hs.aestronglyMeasurable 1 (.of_forall ?_)
  intro ω
  unfold wins
  split <;> simp

lemma wins_swap {A : Finset V} {v w : V} (hv : v ∈ A) (hw : w ∈ A) :
    (∫ ω, wins A v ω ∂priorities V) = ∫ ω, wins A w ω ∂priorities V := by
  let e : Equiv.Perm V := Equiv.swap v w
  have he : A.map e.toEmbedding = A := by
    ext i
    rw [mem_map_equiv]
    by_cases hi : i = v
    · simp [hi,e,hv,hw]
    by_cases hj : i = w
    · simp [hj,e,hv,hw]
    simp [e,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← (priority_move e).integral_comp' (wins A w)]
  refine integral_congr_ae (.of_forall ?_)
  intro ω
  dsimp only
  unfold wins
  have h : picked A (actOnLabels e ω) = {w} ↔ picked A ω = {v} := by
    have ha := picked_map A ω e
    rw [he] at ha
    have hes : ({v} : Finset V).map e.toEmbedding = {w} := by simp [e]
    rw [ha,← hes]
    exact (Finset.map_injective _).eq_iff
  simp only [h]

lemma wins_mean {A : Finset V} {v : V} (hv : v ∈ A) :
    (∫ ω, wins A v ω ∂priorities V) = 1 / (A.card:ℝ) := by
  have hs : (∫ ω, ∑ u ∈ A, wins A u ω ∂priorities V) = 1 := by
    have h : (fun ω => ∑ u ∈ A, wins A u ω) =ᵐ[priorities V] fun _ => (1:ℝ) := by
      filter_upwards [ae_picked ⟨v,hv⟩] with ω hω
      obtain ⟨i,hi,he⟩ := hω
      simp [wins,he,hi]
    rw [integral_congr_ae h]
    simp
  rw [integral_finsetSum A (fun i _ => wins_int _ i)] at hs
  have he : ∑ i ∈ A, (∫ ω, wins A i ω ∂priorities V) =
      ∑ _ ∈ A, (∫ ω, wins A v ω ∂priorities V) :=
    sum_congr rfl fun _ hi => wins_swap hi hv
  rw [he,sum_const,nsmul_eq_mul] at hs
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨v,hv⟩).ne'),mul_comm]
  exact hs

lemma picked_sub {A B : Finset V} {i : V} {ω : V → ℝ}
    (hsub : A ⊆ B) (hi : i ∈ A) (hb : picked B ω = {i}) : picked A ω = {i} := by
  have hmin := (mem_picked.mp (show i ∈ picked B ω by simp [hb])).2
  ext j
  rw [mem_singleton,mem_picked]
  constructor
  · rintro ⟨hj,hm⟩
    have hu : j ∈ picked B ω :=
      mem_picked.mpr ⟨hsub hj, fun k hk => (hm i hi).trans (hmin k hk)⟩
    simpa [hb] using hu
  · rintro rfl
    exact ⟨hi,fun k hk => hmin k (hsub hk)⟩

lemma win_bound (A B : Finset V) (ω : V → ℝ) :
    (∑ i ∈ A ∩ B, wins (A ∪ B) i ω) ≤
      if picked A ω = picked B ω then 1 else 0 := by
  by_cases h : ∃ i ∈ A ∩ B, picked (A ∪ B) ω = {i}
  · obtain ⟨i,hi,he⟩ := h
    have ha := picked_sub (subset_union_left (s₂ := B)) (mem_inter.mp hi).1 he
    have hb := picked_sub (subset_union_right (s₁ := A)) (mem_inter.mp hi).2 he
    simp [wins,he,ha,hb,hi]
  · push Not at h
    have hz := sum_eq_zero (s := A ∩ B) (f := fun i => wins (A ∪ B) i ω)
      (fun i hi => by simp [wins,h i hi])
    rw [hz]
    split <;> norm_num

end FiberBound
