module

public import FiberBound.Components
public import FiberBound.Sampling
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def saturated (C : V → Finset V) (A : Finset V) := ∀ v ∈ A, C v ⊆ A

def merge (C D : V → Finset V) (v : V) := if saturated C (D v) then D v else C v

lemma cells.le_merge {C : V → Finset V} (_hc : cells C) {D : V → Finset V} (hd : cells D) (v : V) :
    C v ⊆ merge C D v := by
  unfold merge
  split
  · rename_i h
    exact h v (hd.1 v)
  · exact Subset.rfl

lemma cells.merge {C D : V → Finset V} (hc : cells C) (hd : cells D) : cells (merge C D) := by
  refine ⟨fun v => hc.le_merge hd v (hc.1 _),fun v w h => ?_⟩
  unfold FiberBound.merge at h ⊢
  split at h
  · rename_i ht
    rw [hd.2 _ _ h,ite_eq_left ht,ite_eq_left ht]
  · rename_i hn
    have hw : ¬ saturated C (D w) := by
      intro h'
      have hv := h' w (hd.1 _) ((hc.mem_iff _ _).mp h)
      exact hn (by rw [hd.2 _ _ hv]; exact h')
    rw [ite_eq_right hw,ite_eq_right hn,hc.2 _ _ h]

lemma merge_map {C D C' D' : V → Finset V} (π : Equiv.Perm V)
    (hc : ∀ v, C' (π v) = (C v).map π.toEmbedding)
    (hd : ∀ v, D' (π v) = (D v).map π.toEmbedding)
    (v : V) : merge C' D' (π v) = (merge C D v).map π.toEmbedding := by
  have ht : saturated C' (D' (π v)) ↔ saturated C (D v) := by
    constructor
    · intro h w hw
      have hs := h (π w) (by simp [hd,hw])
      rwa [hc,hd,map_subset_map] at hs
    · intro h w hw
      obtain ⟨u,rfl⟩ := π.surjective w
      rw [hc,hd,map_subset_map]
      exact h u (by simpa [hd] using hw)
  simp only [merge,ht]
  simp only [hc,hd]
  split <;> rfl

lemma readable.merge [Countable V] [MeasurableSpace Ω] {C D : Ω → V → Finset V}
    (hc : readable C) (hd : readable D) :
    readable fun ω => merge (C ω) (D ω) := by
  refine readable_of_mem fun v w => ?_
  have hs : Measurable fun ω => saturated (C ω) (D ω v) := by
    refine Measurable.forall fun i => (readable_mem hd v i).imp (Measurable.forall fun j => ?_)
    exact (readable_mem hc i j).imp (readable_mem hd v j)
  have he : (fun ω => w ∈ FiberBound.merge (C ω) (D ω) v) =
      fun ω => if saturated (C ω) (D ω v) then w ∈ D ω v else w ∈ C ω v := by
    funext ω
    unfold FiberBound.merge
    split <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_setOfPred.mpr hs) (readable_mem hd v w) (readable_mem hc v w)

lemma merge_gain (he : cayley R e S) {s : G} (hs : s ∈ S)
    {C D : V → Finset V} (hc : cells C) (hd : cells D)
    (hsep : e s ∉ C (e 1)) (hD : D (e 1) = C (e 1) ∪ C (e s)) :
    induced R (C (e 1)) (e 1) < induced R (merge C D (e 1)) (e 1) := by
  have h : saturated C (D (e 1)) := by
    rw [hD]
    intro v hv
    rcases mem_union.mp hv with h|h
    · rw [hc.2 _ _ h]; exact subset_union_left
    · rw [hc.2 _ _ h]; exact subset_union_right
  have ha : e s ∈ merge C D (e 1) := by
    rw [merge,ite_eq_left h,hD]
    exact mem_union_right _ (hc.1 _)
  unfold induced
  apply Nat.cast_lt.mpr
  apply card_lt_card
  exact ⟨filter_subset_filter _ (hc.le_merge hd _),fun h' => hsep (mem_filter.mp
    (h' (mem_filter.mpr ⟨ha,(he.2.2.2 _ _).mpr (by simpa)⟩))).1⟩

lemma sample_exact (e : G ≃ V) (K : Finset V) (h : e 1 ∈ K) :
    0 < priorities G {ω | sample e K ω (e 1) = K} := by
  let A := K.biUnion (centers e K)
  have hk : K.Nonempty := ⟨_,h⟩
  have he : (1:G) ∈ A := mem_biUnion.mpr ⟨e 1,h,by simp [h]⟩
  have hmean : 0 < ∫ ω, wins A 1 ω ∂priorities G := by
    rw [wins_mean he]
    exact one_div_pos.mpr (by exact_mod_cast card_pos.mpr ⟨_,he⟩)
  rw [integral_pos_iff_support_of_nonneg (fun _ => by unfold wins; split <;> norm_num)
    (wins_int A 1)] at hmean
  refine hmean.trans_le (measure_mono fun ω hω => ?_)
  have ht : picked A ω = {1} := by
    change wins A 1 ω ≠ 0 at hω
    by_contra h'
    simp [wins,h'] at hω
  have hw (v : V) (hv : v ∈ K) : picked (centers e K v) ω = {1} :=
    picked_sub (fun i hi => mem_biUnion.mpr ⟨v,hv,hi⟩) (by simp [hv]) ht
  change sample e K ω (e 1) = K
  ext v
  rw [mem_sample e hk,hw _ h]
  refine ⟨fun h' => ?_,fun hv => (hw _ hv).symm⟩
  have h1 : (1:G) ∈ picked (centers e K v) ω := h' ▸ mem_singleton_self _
  simpa using (mem_picked.mp h1).1

lemma separated [Countable V] [Infinite V] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (he : cayley R e S) {C : Ω → V → Finset V}
    (hc : ∀ ω, cells (C ω))
    (hs : ∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) :
    ∃ s ∈ S, ∃ K : Finset V, e 1 ∈ K ∧
      0 < μ {ω | e s ∉ C ω (e 1) ∧ K = C ω (e 1) ∪ C ω (e s)} := by
  by_contra! hn
  let : Countable G := e.countable_iff.mpr inferInstance
  have hu : ∀ᵐ ω ∂μ, ∀ s ∈ S, e s ∈ C ω (e 1) := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun hs' => ?_
    have hk : ∀ᵐ ω ∂μ, ∀ K : Finset V, e 1 ∈ K →
        ¬ (e s ∉ C ω (e 1) ∧ K = C ω (e 1) ∪ C ω (e s)) := by
      refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun hK => ?_
      rw [ae_iff]
      simp only [not_not]
      exact nonpos_iff_eq_zero.mp (hn s hs' K hK)
    exact hk.mono fun ω hω => of_not_not fun h =>
      hω _ (mem_union_left _ ((hc ω).1 _)) ⟨h,rfl⟩
  have ht : ∀ᵐ ω ∂μ, ∀ g : G, ∀ s ∈ S, e (g*s) ∈ C ω (e g) := by
    refine ae_all_iff.mpr fun g => ?_
    obtain ⟨τ,hτ,h⟩ := hs g⁻¹
    filter_upwards [hτ.quasiMeasurePreserving.ae hu] with ω hω
    intro s hs'
    have h₁ : move e g⁻¹ (e g) = e 1 := by simp [move_apply]
    have h₂ : move e g⁻¹ (e (g*s)) = e s := by simp [move_apply]
    have h' := hω s hs'
    rwa [← h₁,← h₂,h,mem_map_equiv,Equiv.symm_apply_apply] at h'
  obtain ⟨ω,hω⟩ := ht.exists
  have hall (g : G) : e g ∈ C ω (e 1) := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [he.2.2.1]; trivial
    refine Subgroup.closure_induction_right (p := fun x _ => e x ∈ C ω (e 1))
      ((hc ω).1 _) ?_ ?_ hg
    · intro x _ s h ih
      rw [← (hc ω).2 _ _ ih]
      exact hω x s h
    · intro x _ s h ih
      rw [← (hc ω).2 _ _ ih]
      exact hω x _ (he.2.1 _ h)
  refine Set.infinite_univ.not_finite ((C ω (e 1)).finite_toSet.subset ?_)
  intro v _
  obtain ⟨g,rfl⟩ := e.surjective v
  exact hall g

lemma law_improve [Countable V] [Infinite V] (he : cayley R e S)
    (b : ℝ) (hb : b ∈ lawScores R e) : ∃ c ∈ lawScores R e, b < c := by
  obtain ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩ := hb
  obtain ⟨s,hs',K,hK,hp⟩ := separated he hc hs
  have hk : K.Nonempty := ⟨_,hK⟩
  let Z := Ω × (G → ℝ)
  let ν := μ.prod (priorities G)
  let F (z : Z) := C z.1
  let D (z : Z) := sample e K z.2
  let A (z : Z) := merge (F z) (D z)
  have hf : readable F := fun v B => (hr v B).preimage measurable_fst
  have hd : readable D := fun v B => ((sample_readable e hk) v B).preimage measurable_snd
  have ha : readable A := hf.merge hd
  have ha' (z : Z) : cells (A z) := (hc z.1).merge (sample_cells e hk z.2)
  refine ⟨_,⟨Z,inferInstance,ν,A,inferInstance,ha',ha,?_,rfl⟩,?_⟩
  · intro g
    obtain ⟨τ,hτ,h⟩ := hs g
    refine ⟨τ.prodCongr (actOnLabels (Equiv.mulLeft g)),hτ.prod (priority_move _),?_⟩
    intro z v
    exact merge_map _ (h z.1) (sample_equiv e hk g z.2) v
  · let f (z : Z) := induced R (F z (e 1)) (e 1)
    let g (z : Z) := induced R (A z (e 1)) (e 1)
    have hi : Integrable f ν := hf.int (e 1) (fun K => induced R K (e 1)) _
      (fun _ => he.bound _ _)
    have hj : Integrable g ν := ha.int (e 1) (fun K => induced R K (e 1)) _
      (fun _ => he.bound _ _)
    have hge (z : Z) : 0 ≤ (g-f) z := by
      apply sub_nonneg.mpr
      exact Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ ((hc z.1).le_merge (sample_cells e hk z.2) _)))
    have hpos : 0 < ∫ z, (g-f) z ∂ν := by
      rw [integral_pos_iff_support_of_nonneg hge (hj.sub hi)]
      let E := {ω | e s ∉ C ω (e 1) ∧ K = C ω (e 1) ∪ C ω (e s)}
      let H := {ω | sample e K ω (e 1) = K}
      have hprob : 0 < ν (E ×ˢ H) := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos hp.ne' (sample_exact e K hK).ne'
      refine hprob.trans_le (measure_mono ?_)
      rintro ⟨ω,θ⟩ ⟨⟨hsep,hE⟩,hH⟩
      exact (sub_pos.mpr (merge_gain he hs' (hc ω) (sample_cells e hk θ)
        hsep (Eq.trans hH hE))).ne'
    have hmean : (∫ z, f z ∂ν) = ∫ ω, induced R (C ω (e 1)) (e 1) ∂μ := by
      simpa only [probReal_univ,one_smul] using integral_fun_fst (ν := priorities G) (μ := μ)
        (fun ω => induced R (C ω (e 1)) (e 1))
    rw [← hmean]
    simp only [Pi.sub_apply] at hpos
    rw [integral_sub hj hi,sub_pos] at hpos
    exact hpos

/-- Proposition 10 `prop:nonattainment`.
Some invariant finite-cluster law strictly improves any given one on an infinite graph. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by
  obtain ⟨h₁,h₂⟩ := completion R e S he
  obtain ⟨c,hc,hbc⟩ := h₂ b hb
  obtain ⟨d,hd,hcd⟩ := law_improve he c hc
  exact ⟨d,h₁ hd,hbc.trans_lt hcd⟩

end FiberBound
