module

public import FiberBound.RenewalGain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma full [Infinite V] (he : cayley R e S) : marked R (e 1) := by
  have reach (g : G) : ReflTransGen R (e 1) (e g) := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [he.2.2.1]; trivial
    refine Subgroup.closure_induction_right (p := fun x _ => ReflTransGen R (e 1) (e x))
      .refl ?_ ?_ hg
    · intro x _ s hs ih
      exact ih.tail ((he.2.2.2 _ _).mpr (by simpa))
    · intro x _ s hs ih
      exact ih.tail ((he.2.2.2 _ _).mpr (by simpa using he.2.1 _ hs))
  intro hf
  refine Set.infinite_univ.not_finite (hf.subset fun v _ => ?_)
  obtain ⟨g,rfl⟩ := e.surjective v
  exact reach g

lemma full_degree (he : cayley R e S) : degree e S R = S.card := by
  have hs (s : G) (h : s ∈ S) : R (e 1) (e s) := (he.2.2.2 _ _).mpr (by simpa)
  exact (sum_congr (g := fun _ => (1:ℝ)) rfl
    (fun s h => ite_eq_left (hs s h))).trans (by simp)

lemma bounded {θ z : ℝ} (hz : z ∈ rootScores R e S θ) : z ≤ S.card := by
  obtain ⟨Y,m,ν,D,hν,_,hm,_,_,rfl⟩ := hz
  have hb (y : Y) : degree e S (D y) ≤ (S.card:ℝ) := by
    have hl := sum_le_card_nsmul S
      (fun s => if D y (e 1) (e s) then (1:ℝ) else 0) (1:ℝ)
      (fun _ _ => by split <;> norm_num)
    simpa only [degree,nsmul_eq_mul,mul_one] using hl
  have hu := integral_mono (degree_int hm e S (μ := ν)) (integrable_const (S.card:ℝ)) hb
  simpa [degree] using hu

lemma coin {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∃ (ν : Measure ℝ) (E : Set ℝ), IsProbabilityMeasure ν ∧ MeasurableSet E ∧ ν.real E = θ := by
  refine ⟨volume.restrict (Set.Icc 0 1),Set.Icc 0 θ,
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩,measurableSet_Icc,?_⟩
  rw [Measure.real,Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc le_rfl hθ'),Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hθ]

lemma mixture_degree [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {E : Set ℝ} (hE : MeasurableSet E)
    (f : Ω → ℝ) (hf : Integrable f μ) (c : ℝ) :
    (∫ z : Ω × ℝ, if z.2 ∈ E then c else f z.1 ∂μ.prod ν) =
      (1-ν.real E)*(∫ ω, f ω ∂μ) + ν.real E*c := by
  let g (ω : Ω) := c - f ω
  have hg : Integrable g μ := (integrable_const c).sub hf
  have hi : Integrable (E.indicator (1 : ℝ → ℝ)) ν := (integrable_const _).indicator hE
  have eq (z : Ω × ℝ) : (if z.2 ∈ E then c else f z.1) =
      f z.1 + g z.1 * E.indicator 1 z.2 := by
    by_cases hz : z.2 ∈ E <;> simp [hz,g]
  have hm : (∫ ω, g ω ∂μ) = c - ∫ ω, f ω ∂μ := by
    unfold g
    rw [integral_sub (integrable_const _) hf,integral_const,probReal_univ,one_smul]
  simp_rw [eq]
  rw [integral_add (hf.comp_fst ν) (hg.mul_prod hi),integral_fun_fst,integral_prod_mul,
    probReal_univ,one_smul,integral_indicator_one hE,hm]
  ring

/-- A global coin selects the all-open graph or a finite-cluster bond law. -/
lemma mixture [Infinite V] (he : cayley R e S) {θ x : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hx : x ∈ bondScores R e S) : (1-θ)*x + θ*S.card ∈ rootScores R e S θ := by
  obtain ⟨Ω,m,μ,B,hμ,hb,hm,hs,rfl⟩ := hx
  obtain ⟨ν,E,hν,hE,hp⟩ := coin hθ hθ'
  let M (z : Ω × ℝ) := if z.2 ∈ E then R else B z.1
  refine ⟨Ω × ℝ,inferInstance,μ.prod ν,M,inferInstance,?_,?_,?_,?_,?_⟩
  · intro z v w
    unfold M
    split
    · exact fun h => ⟨h,he.symmetric h⟩
    · exact (hb z.1).1 _ _
  · intro v w
    have eq : (fun z : Ω × ℝ => M z v w) =
        fun z => if z.2 ∈ E then R v w else B z.1 v w := by
      funext z
      unfold M
      split <;> rfl
    apply measurableSet_setOfPred.mpr
    rw [eq]
    exact Measurable.ite (hE.preimage measurable_snd) measurable_const
      ((measurableSet_setOfPred.mp (hm v w)).comp measurable_fst)
  · intro g
    obtain ⟨τ,hτ,h⟩ := hs g
    refine ⟨τ.prodCongr (MeasurableEquiv.refl ℝ),hτ.prod (MeasurePreserving.id ν),?_⟩
    intro z v w
    change M (τ z.1,z.2) (move e g v) (move e g w) ↔ _
    unfold M
    dsimp only
    split
    · exact he.move_iff _ _ _
    · exact h _ _ _
  · have eq : {z | marked (M z) (e 1)} = Set.univ ×ˢ E := by
      ext z
      change marked (M z) (e 1) ↔ z.1 ∈ Set.univ ∧ z.2 ∈ E
      by_cases hz : z.2 ∈ E
      · simp [M,hz,full he]
      · have hn : ¬marked (B z.1) (e 1) := fun hi => hi ((hb z.1).2 _)
        simp [M,hz,hn]
    change θ = (μ.prod ν).real {z | marked (M z) (e 1)}
    rw [eq,Measure.real,Measure.prod_prod,measure_univ,one_mul]
    exact hp.symm
  · have eq (z : Ω × ℝ) : degree e S (M z) =
        if z.2 ∈ E then (S.card:ℝ) else degree e S (B z.1) := by
      unfold M
      split
      · exact full_degree he
      · rfl
    change (1-θ)*(∫ ω, degree e S (B ω) ∂μ) + θ*S.card =
      ∫ z, degree e S (M z) ∂μ.prod ν
    simp_rw [eq]
    rw [mixture_degree hE _ (degree_int hm e S),hp]

end Renewal
end FiberBound
