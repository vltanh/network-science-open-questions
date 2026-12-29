module

public import FiberBound.Sampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Real

variable {G V : Type}

def quiet (A : Finset G) (r : ℝ) : Set (G → ℝ) :=
  (A : Set G).pi fun _ => Set.Ici (1-r)

@[simp] lemma mem_quiet {A : Finset G} {r : ℝ} {ω : G → ℝ} :
    ω ∈ quiet A r ↔ ∀ i ∈ A, 1-r ≤ ω i := Iff.rfl

lemma quiet_measurable (A : Finset G) (r : ℝ) : MeasurableSet (quiet A r) :=
  MeasurableSet.pi A.finite_toSet.countable (fun _ _ => measurableSet_Ici)

lemma quiet_prob (A : Finset G) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (priorities G).real (quiet A r) = r^A.card := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let : IsProbabilityMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩
  have he : (μ (Set.Ici (1-r))).toReal = r := by
    have h : Set.Ici (1-r) ∩ Set.Icc 0 1 = Set.Icc (1-r) 1 := by
      ext x
      exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,(sub_nonneg.mpr hr').trans hx.1,hx.2⟩⟩
    unfold μ
    rw [Measure.restrict_apply measurableSet_Ici,h,Real.volume_Icc,
      show 1-(1-r) = r by ring, ENNReal.toReal_ofReal hr]
  rw [Measure.real_def,quiet,priorities,Measure.infinitePi_pi
    (fun _ => μ) (fun _ _ => measurableSet_Ici),ENNReal.toReal_prod]
  simp [he]

def favorable (i j : G) : Set (G → ℝ) := quiet {j} (1/2) \ quiet {i,j} (1/2)

lemma favorable_measurable (i j : G) : MeasurableSet (favorable i j) :=
  (quiet_measurable _ _).diff (quiet_measurable _ _)

lemma favorable_prob (i j : G) (h : i ≠ j) : (priorities G).real (favorable i j) = 1/4 := by
  have hx : quiet {i,j} (1/2) ⊆ quiet {j} (1/2) := by
    intro ω hω
    simp_all
  rw [favorable,measureReal_sdiff hx (quiet_measurable _ _),quiet_prob _ _ (by norm_num)
    (by norm_num),quiet_prob _ _ (by norm_num) (by norm_num)]
  norm_num [h]

lemma favorable_mem {i j : G} {ω : G → ℝ} (h : ω ∈ favorable i j) :
    ω i < 1/2 ∧ ¬ ω j < 1/2 := by
  have hj := mem_quiet.mp h.1 j (by simp)
  refine ⟨?_,by linarith⟩
  by_contra! hn
  apply h.2
  refine mem_quiet.mpr fun x hx => ?_
  rcases mem_insert.mp hx with rfl|h'
  · linarith
  · rwa [mem_singleton.mp h']

variable [Group G] {e : G ≃ V} {S : Finset G} {K : Finset V}

def quietRoot (e : G ≃ V) (K : Finset V) (S : Finset G) (r : ℝ) :=
  quiet (centers e K (e 1)) r \
    ⋃ s ∈ S, quiet (centers e K (e 1) ∪ centers e K (e s)) r

lemma quietRoot_measurable (e : G ≃ V) (K : Finset V) (S : Finset G) (r : ℝ) :
    MeasurableSet (quietRoot e K S r) :=
  (quiet_measurable _ _).diff (S.measurableSet_biUnion fun _ _ => quiet_measurable _ _)

lemma quietRoot_excludes (hK : K.Nonempty) {r : ℝ} {ω : G → ℝ}
    (h : ω ∈ quietRoot e K S r) {s : G} (hs : s ∈ S) :
    e s ∉ sample e K ω (e 1) := by
  intro he
  have p := (mem_sample e hK _ _ _).mp he
  have hne : (centers e K (e 1)).Nonempty := card_pos.mp (by simpa using card_pos.mpr hK)
  obtain ⟨i,hi⟩ := picked_nonempty hne ω
  have hi' := mem_quiet.mp h.1 i (mem_picked.mp hi).1
  rw [p] at hi
  apply h.2
  refine Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,mem_quiet.mpr fun t ht => ?_⟩⟩
  rcases mem_union.mp ht with h'|h'
  · exact mem_quiet.mp h.1 _ h'
  · exact hi'.trans ((mem_picked.mp hi).2 _ h')

lemma quietRoot_bound (e : G ≃ V) (hK : K.Nonempty) (S : Finset G) (u : ℝ) (hu : 0 ≤ u) :
    exp (-u)*(1-∑ s ∈ S, exp (-u*(1-overlap e K s/K.card))) ≤
      (priorities G).real (quietRoot e K S (exp (-u/K.card))) := by
  let r := exp (-u/K.card)
  let A := centers e K (e 1)
  let B (s : G) := centers e K (e s)
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
  have hA : (priorities G).real (quiet A r) = exp (-u) := by
    rw [quiet_prob _ _ hr hr']
    dsimp only [A,r]
    rw [card_centers,←exp_natCast_mul,mul_div_cancel₀ _ hn.ne']
  have hB (s : G) (_ : s ∈ S) : (priorities G).real (quiet (A ∪ B s) r) =
      exp (-u)*exp (-u*(1-overlap e K s/K.card)) := by
    have h : ((A ∪ B s).card:ℝ) + (A ∩ B s).card = A.card + ((B s).card:ℝ) :=
      by exact_mod_cast card_union_add_card_inter A (B s)
    have hs : ((A ∪ B s).card:ℝ) = 2*K.card - overlap e K s := by
      unfold overlap
      dsimp [A,B] at h ⊢
      rw [card_centers,card_centers] at h
      linarith
    rw [quiet_prob _ _ hr hr']
    unfold r
    rw [←exp_natCast_mul,hs,←exp_add]
    congr 1
    field_simp
    ring
  have hsub : (⋃ s ∈ S, quiet (A ∪ B s) r) ⊆ quiet A r := by
    intro ω hω
    obtain ⟨s,h⟩ := Set.mem_iUnion.mp hω
    obtain ⟨_,h'⟩ := Set.mem_iUnion.mp h
    exact mem_quiet.mpr fun i hi => mem_quiet.mp h' _ (mem_union_left _ hi)
  rw [quietRoot,measureReal_sdiff hsub (S.measurableSet_biUnion fun _ _ => quiet_measurable _ _)]
  have hm := measureReal_biUnion_finset_le (μ := priorities G) S (fun s => quiet (A ∪ B s) r)
  rw [sum_congr rfl hB,←mul_sum] at hm
  rw [hA,mul_sub,mul_one]
  exact sub_le_sub_left hm _

end FiberBound
