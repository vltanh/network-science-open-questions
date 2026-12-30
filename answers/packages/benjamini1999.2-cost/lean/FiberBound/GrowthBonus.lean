module

public import FiberBound.GrowthSample
public import FiberBound.GrowthPatch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open Real MeasureTheory

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}
variable {F K : Finset V} {r : ℝ}

/-- Centers of translates of K meeting F. -/
def meeting (e : G ≃ V) (F K : Finset V) := F.biUnion (centers e K)

lemma meeting_one (e : G ≃ V) (hF : F.Nonempty) : (1:G) ∈ meeting e F F := by
  obtain ⟨v,hv⟩ := hF
  exact mem_biUnion.mpr ⟨v,hv,by simp [hv]⟩

lemma meeting_le (e : G ≃ V) (F K : Finset V) :
    (meeting e F K).card ≤ F.card * K.card := by
  refine card_biUnion_le.trans ?_
  simp [card_centers]

lemma meeting_quiet (e : G ≃ V) (hk : K.Nonempty) (F : Finset V) (u : ℝ) (hu : 0 ≤ u) :
    exp (-u*F.card) ≤ (priorities G).real (quiet (meeting e F K) (exp (-u/K.card))) := by
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have h : -u/K.card ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
  rw [quiet_prob _ _ (exp_pos _).le (exp_le_one_iff.mpr h),←exp_natCast_mul,exp_le_exp]
  have hd : ((meeting e F K).card:ℝ) ≤ (F.card:ℝ) * K.card := by
    exact_mod_cast meeting_le e F K
  refine le_trans ?_ (mul_le_mul_of_nonpos_right hd h)
  exact le_of_eq (by field_simp)

def best (e : G ≃ V) (F : Finset V) : Set (G → ℝ) :=
  {ω | picked (meeting e F F) ω = {1}}

lemma best_meas (e : G ≃ V) (F : Finset V) : MeasurableSet (best e F) := by
  refine measurableSet_setOfPred.mpr (bounded_eq (insert 1 (meeting e F F))
    _ _ ?_ (measurable_pick_mem _) (fun _ => measurable_const))
  intro ω
  exact ⟨fun i hi => mem_insert_of_mem (mem_picked.mp hi).1, by simp⟩

lemma best_mass (e : G ≃ V) (hF : F.Nonempty) :
    (priorities G).real (best e F) = 1 / (meeting e F F).card := by
  rw [← integral_indicator_one (best_meas e F)]
  refine Eq.trans ?_ (wins_mean (meeting_one e hF))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  by_cases h : picked (meeting e F F) ω = {1} <;> simp [best,Set.indicator,wins,h]

lemma best_pick {ω : G → ℝ} (h : ω ∈ best e F) {v : V} (hv : v ∈ F) :
    picked (centers e F v) ω = {1} :=
  picked_sub (fun i hi => mem_biUnion.mpr ⟨v,hv,hi⟩) (by simp [hv]) h

lemma best_cell {ω : G → ℝ} (h : ω ∈ best e F) {v : V} (hv : v ∈ F) :
    sample e F ω v = F := by
  ext w
  rw [mem_sample e ⟨v,hv⟩,best_pick h hv]
  refine ⟨fun h' => ?_,fun hw => (best_pick h hw).symm⟩
  have h1 : (1:G) ∈ picked (centers e F w) ω := h' ▸ mem_singleton_self _
  simpa using (mem_picked.mp h1).1

/-- F is wholly unassigned and its center wins everywhere in the second sample. -/
def seed (e : G ≃ V) (F K : Finset V) (r : ℝ) : Set (Draw G) :=
  quiet (meeting e F K) r ×ˢ best e F

lemma seed_meas (e : G ≃ V) (F K : Finset V) (r : ℝ) : MeasurableSet (seed e F K r) :=
  (quiet_measurable _ _).prod (best_meas _ _)

lemma root_pick {g : G} (hg : g ∈ centers e F (e 1)) {z : Draw G}
    (hz : z ∈ relabel g '' seed e F K r) :
    picked (centers e F (e 1)) z.2 = {g} := by
  obtain ⟨z,hz,rfl⟩ := hz
  have hv : e g⁻¹ ∈ F := by simpa using hg
  have h := picked_map (centers e F (e g⁻¹)) z.2 (Equiv.mulLeft g)
  rw [←centers_move,best_pick hz.2 hv] at h
  change picked _ (actOnLabels (Equiv.mulLeft g) z.2) = _
  simpa [move_apply] using h

/-- Distinct winning centers through the root define disjoint events. -/
def seen (e : G ≃ V) (F K : Finset V) (r : ℝ) : Set (Draw G) :=
  ⋃ g ∈ centers e F (e 1), relabel g '' seed e F K r

lemma seen_meas (e : G ≃ V) (F K : Finset V) (r : ℝ) : MeasurableSet (seen e F K r) :=
  Finset.measurableSet_biUnion _ fun g _ =>
    (relabel g).measurableSet_image.mpr (seed_meas _ _ _ _)

lemma seen_mass (e : G ≃ V) (hF : F.Nonempty) (hk : K.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    F.card * (exp (-u*F.card) * (1/(meeting e F F).card)) ≤
      (prob G).real (seen e F K (exp (-u/K.card))) := by
  let E := seed e F K (exp (-u/K.card))
  have hm := seed_meas e F K (exp (-u/K.card))
  have hd : (↑(centers e F (e 1)) : Set G).PairwiseDisjoint (fun g => relabel g '' E) := by
    refine Set.pairwiseDisjoint_iff.mpr ?_
    rintro g hg g' hg' ⟨z,hz,hz'⟩
    exact singleton_injective ((root_pick hg hz).symm.trans (root_pick hg' hz'))
  have heq (g : G) (_ : g ∈ centers e F (e 1)) :
      (prob G).real (relabel g '' E) = (prob G).real E := by
    rw [MeasurableEquiv.image_eq_preimage_symm,measureReal_def,
      (MeasurePreserving.symm _ (preserve g)).measure_preimage hm.nullMeasurableSet]
    rfl
  rw [seen,measureReal_biUnion_finset hd (fun g _ => (relabel g).measurableSet_image.mpr hm),
    sum_congr rfl heq,sum_const,nsmul_eq_mul,card_centers]
  unfold E seed prob
  rw [measureReal_prod_prod,best_mass e hF]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (meeting_quiet e hk F u hu) (by positivity)) (by positivity)

lemma seen_credit [Countable V] (he : cayley R e S) (hF : F.Nonempty) (hk : K.Nonempty)
    {z : Draw G} (hz : z ∈ seen e F K r) :
    ((initial e hk r).patch he hF).credit R z - (initial e hk r).credit R z = surplus R F := by
  obtain ⟨g,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hg,hj⟩ := Set.mem_iUnion.mp hi
  obtain ⟨z,hz',rfl⟩ := hj
  have hv : e g⁻¹ ∈ F := by simpa using hg
  have hd : sample e F (relabel g z).2 (e 1) = F.map (move e g).toEmbedding := by
    have h := sample_equiv e hF g z.2 (e g⁻¹)
    rw [best_cell hz'.2 hv] at h
    change sample e F (actOnLabels (Equiv.mulLeft g) z.2) _ = _
    simpa [move_apply] using h
  have hl : ∀ v ∈ sample e F (relabel g z).2 (e 1), (initial e hk r).late (relabel g z) v := by
    rw [hd]
    intro v h
    obtain ⟨w,hw,rfl⟩ := mem_map.mp h
    apply ((initial e hk r).late_move g z w).mpr
    exact mem_quiet.mpr fun i hi => mem_quiet.mp hz'.1 i (mem_biUnion.mpr ⟨w,hw,hi⟩)
  rw [State.patch_surplus _ he hF _ hl,hd,surplus,mean_map he]
  rfl

/-- Gain from an independent priority family of translates of F. -/
def bonus (R : V → V → Prop) (e : G ≃ V) (F : Finset V) (u : ℝ) : ℝ :=
  surplus R F * (F.card * (exp (-u*F.card) * (1/(meeting e F F).card)))

lemma bonus_nonneg (R : V → V → Prop) (e : G ≃ V) (F : Finset V) (u : ℝ) :
    0 ≤ bonus R e F u := by
  unfold bonus surplus
  positivity

lemma bonus_pos (e : G ≃ V) (hF : F.Nonempty) (h : 2 < meanCell (induced R) F) (u : ℝ) :
    0 < bonus R e F u := by
  have hm : 0 < (meeting e F F).card := card_pos.mpr ⟨_,meeting_one e hF⟩
  have hs : 0 < surplus R F := (sub_pos.mpr h).trans_le (le_max_right _ _)
  have hc := card_pos.mpr hF
  unfold bonus
  positivity

lemma bonus_gain [Countable V] (he : cayley R e S) (hF : F.Nonempty) (hk : K.Nonempty)
    (u : ℝ) (hu : 0 ≤ u) :
    let A := initial e hk (exp (-u/K.card))
    A.value R + bonus R e F u ≤ (A.patch he hF).value R := by
  intro A
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (seen_mass e hF hk u hu)
    (show 0 ≤ surplus R F from le_max_left _ _))) ?_
  exact A.patch_gain he hF _ (seen_meas _ _ _ _) _ fun _ hz => seen_credit he hF hk hz

end FiberBound.Growth
