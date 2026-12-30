module

public import FiberBound.BondDefs
public import FiberBound.General

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma cayley.symmetric (he : cayley R e S) {v w : V} (h : R v w) : R w v := by
  obtain ⟨a,rfl⟩ := e.surjective v
  obtain ⟨b,rfl⟩ := e.surjective w
  exact (he.2.2.2 _ _).mpr (by simpa using he.2.1 _ ((he.2.2.2 _ _).mp h))

def withinCells (R : V → V → Prop) (C : V → Finset V) (v w : V) := R v w ∧ w ∈ C v

lemma cells.within (he : cayley R e S) {C : V → Finset V} (hc : cells C) :
    finiteBonds R (withinCells R C) := by
  refine ⟨fun v w h => ⟨h.1,he.symmetric h.1,(hc.mem_iff _ _).mp h.2⟩,fun v => ?_⟩
  refine (C v).finite_toSet.subset ?_
  intro w hw
  change ReflTransGen (withinCells R C) v w at hw
  induction hw with
  | refl => exact hc.1 _
  | tail _ h ih =>
    rw [← hc.2 _ _ ih]
    exact h.2

variable {B : Ω → V → V → Prop}

def components (h : ∀ ω, finiteBonds R (B ω)) (ω : Ω) (v : V) :=
  ((h ω).2 v).toFinset

lemma mem_components (h : ∀ ω, finiteBonds R (B ω)) (ω : Ω) (v w : V) :
    w ∈ components h ω v ↔ ReflTransGen (B ω) v w := Set.Finite.mem_toFinset _

lemma components_cells (h : ∀ ω, finiteBonds R (B ω)) (ω : Ω) : cells (components h ω) := by
  refine ⟨fun v => (mem_components h _ _ _).mpr .refl,fun v w hw => ?_⟩
  rw [mem_components] at hw
  let : Std.Symm (B ω) := ⟨fun v w h' => ((h ω).1 v w h').2⟩
  have hh := ReflTransGen.stdSymm.symm _ _ hw
  ext u
  rw [mem_components,mem_components]
  exact ⟨fun hu => hw.trans hu,fun hu => hh.trans hu⟩

lemma components_map (h : ∀ ω, finiteBonds R (B ω)) (τ : Ω → Ω) (π : Equiv.Perm V)
    (he : ∀ ω v w, B (τ ω) (π v) (π w) ↔ B ω v w)
    (ω : Ω) (v : V) : components h (τ ω) (π v) = (components h ω v).map π.toEmbedding := by
  ext w
  obtain ⟨u,rfl⟩ := π.surjective w
  rw [mem_map_equiv,Equiv.symm_apply_apply,mem_components,mem_components]
  have h1 (v w : V) : B ω v w → B (τ ω) (π v) (π w) := (he ω v w).mpr
  have h2 (v w : V) : B (τ ω) v w → B ω (π.symm v) (π.symm w) := by
    simpa using (he ω (π.symm v) (π.symm w)).mp
  constructor
  · intro hv
    have ht : ReflTransGen (B ω) (π.symm (π v)) (π.symm (π u)) :=
      ReflTransGen.lift π.symm h2 _ _ hv
    simpa using ht
  · exact ReflTransGen.lift π h1 _ _

def walk (A : V → V → Prop) (v : V) : ℕ → V → Prop
  | 0,w => v = w
  | n+1,w => ∃ u, walk A v n u ∧ A u w

lemma connected_iff (A : V → V → Prop) (v w : V) :
    ReflTransGen A v w ↔ ∃ n, walk A v n w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ h ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,hn,h⟩
  · rintro ⟨n,h⟩
    induction n generalizing w with
    | zero =>
      change v = w at h
      subst w; exact .refl
    | succ n ih =>
      obtain ⟨u,hu,h⟩ := h
      exact (ih _ hu).tail h

variable [MeasurableSpace Ω]

lemma readable_mem {C : Ω → V → Finset V} (hr : readable C) (v w : V) :
    Measurable fun ω => w ∈ C ω v :=
  measurableSet_setOfPred.mp (hr v {A | w ∈ A})

lemma readable_of_mem [Countable V] {C : Ω → V → Finset V}
    (h : ∀ v w, Measurable fun ω => w ∈ C ω v) : readable C := by
  intro v A
  have he : {ω | C ω v ∈ A} = ⋃ K ∈ A, {ω | ∀ w, w ∈ C ω v ↔ w ∈ K} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    exact ⟨fun h' => ⟨_,h',fun _ => Iff.rfl⟩,
      fun ⟨K,hK,heq⟩ => (Finset.ext heq).symm ▸ hK⟩
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
    measurableSet_setOfPred.mpr (Measurable.forall fun w => (h v w).iff measurable_const)

lemma components_readable [Countable V] (h : ∀ ω, finiteBonds R (B ω))
    (hm : ∀ v w, MeasurableSet {ω | B ω v w}) : readable (components h) := by
  refine readable_of_mem fun v w => ?_
  simp only [mem_components,connected_iff]
  refine Measurable.exists fun n => ?_
  induction n generalizing w with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.exists fun u => (ih u).and (measurableSet_setOfPred.mp (hm u w))

/-- Lemma 3 `lem:completion`.
Completing cells and taking finite connected components preserve the supremum. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by
  constructor
  · rintro _ ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩
    have hro : readable C := hr
    refine ⟨Ω,m,μ,fun ω => withinCells R (C ω),hμ,fun ω => (hc ω).within he,?_,?_,?_⟩
    · exact fun v w => measurableSet_setOfPred.mpr
        (measurable_const.and (readable_mem hro v w))
    · intro g
      obtain ⟨τ,hτ,h⟩ := hs g
      refine ⟨τ,hτ,fun ω v w => ?_⟩
      simp only [withinCells,h,mem_map_equiv,Equiv.symm_apply_apply,he.move_iff]
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp only
      rw [he.degree]
      refine sum_congr rfl fun s hs => ?_
      have h : R (e 1) (e s) := (he.2.2.2 _ _).mpr (by simpa)
      simp only [one_mul,withinCells,h,true_and]
  · rintro _ ⟨Ω,m,μ,B,hμ,hb,hm,hs,rfl⟩
    have hr := components_readable hb hm
    refine ⟨_,⟨Ω,m,μ,components hb,hμ,components_cells hb,hr,?_,rfl⟩,?_⟩
    · intro g
      obtain ⟨τ,hτ,h⟩ := hs g
      exact ⟨τ,hτ,components_map hb τ _ h⟩
    · have hi (s : G) (_ : s ∈ S) :
          Integrable (fun ω => if B ω (e 1) (e s) then (1:ℝ) else 0) μ := by
        have h : Measurable (fun ω => if B ω (e 1) (e s) then (1:ℝ) else 0) :=
          Measurable.ite (hm _ _) measurable_const measurable_const
        exact Integrable.of_bound h.aestronglyMeasurable 1
          (.of_forall (fun ω => by split <;> simp))
      refine integral_mono (integrable_finsetSum _ hi)
        (hr.int _ (fun K => induced R K (e 1)) _ (fun _ => he.bound _ _)) (fun ω => ?_)
      dsimp only
      rw [he.degree]
      refine sum_le_sum fun s _ => ?_
      rw [one_mul]
      by_cases h : B ω (e 1) (e s)
      · have hu := (mem_components hb ω _ _).mpr (ReflTransGen.single h)
        simp [h,hu]
      · rw [ite_eq_right h]
        split <;> norm_num

lemma scores_dual (he : cayley R e S) (c : ℝ) :
    c ∈ boundaryRatios e S ↔ S.card-c ∈ finiteScores R := by
  have hsum (K : Finset V) (hK : K.Nonempty) :
      (∑ v ∈ K, induced R K v) / K.card +
        (∑ v ∈ K, ∑ s ∈ S, if e (e.symm v*s) ∉ K then (1:ℝ) else 0) / K.card = S.card := by
    have hp : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
    rw [← add_div,← sum_add_distrib,div_eq_iff hp.ne',mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨g,rfl⟩ := e.surjective v
    rw [he.degree,Equiv.symm_apply_apply,← sum_add_distrib]
    exact (sum_congr (g := fun _ => (1:ℝ)) rfl
      (fun s _ => by split_ifs <;> norm_num)).trans (by simp)
  constructor
  · rintro ⟨K,hK,rfl⟩
    exact ⟨K,hK,by linarith [hsum K hK]⟩
  · rintro ⟨K,hK,hc⟩
    exact ⟨K,hK,by linarith [hsum K hK]⟩

/-- Equation (1) `eq:isoperimetry`.
The finite-score supremum and edge-boundary infimum sum to the degree. -/
theorem isoperimetry {G V : Type} [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (a : ℝ) :
    IsLUB (finiteScores R) a ↔ IsGLB (boundaryRatios e S) (S.card-a) := by
  have hd (c : ℝ) : S.card-c ∈ boundaryRatios e S ↔ c ∈ finiteScores R := by
    rw [scores_dual he,sub_sub_cancel]
  constructor
  · intro h
    refine ⟨fun c hc => ?_,fun b hb => ?_⟩
    · linarith [h.1 ((scores_dual he c).mp hc)]
    have hu : S.card-b ∈ upperBounds (finiteScores R) :=
      fun c hc => by linarith [hb ((hd c).mpr hc)]
    linarith [h.2 hu]
  · intro h
    refine ⟨fun c hc => ?_,fun b hb => ?_⟩
    · linarith [h.1 ((hd c).mpr hc)]
    have hu : S.card-b ∈ lowerBounds (boundaryRatios e S) :=
      fun c hc => by linarith [hb ((scores_dual he c).mp hc)]
    linarith [h.2 hu]

end FiberBound
