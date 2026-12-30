module

public import FiberBound.IntervalLower
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Renewal

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- A bit at each ordered pair encodes a possible arrow. -/
abbrev Config (V : Type) := V × V → Bool

def edge (R : V → V → Prop) (x : Config V) (v w : V) : Prop :=
  R v w ∧ (x (v,w) = true ∨ x (w,v) = true)

def transport (e : G ≃ V) (g : G) : Config V ≃ᵐ Config V :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) ((move e g).prodCongr (move e g))

lemma transport_apply (e : G ≃ V) (g : G) (x : Config V) (v w : V) :
    transport e g x (move e g v,move e g w) = x (v,w) :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool)
    ((move e g).prodCongr (move e g)) x (v,w)

lemma transport_continuous (e : G ≃ V) (g : G) : Continuous (transport e g) := by
  refine continuous_pi fun p => ?_
  obtain ⟨v,w⟩ := p
  obtain ⟨v,rfl⟩ := (move e g).surjective v
  obtain ⟨w,rfl⟩ := (move e g).surjective w
  simp only [transport_apply]
  exact continuous_apply _

lemma edge_move (he : cayley R e S) (g : G) (x : Config V) (v w : V) :
    edge R (transport e g x) (move e g v) (move e g w) ↔ edge R x v w := by
  simp only [edge,he.move_iff,transport_apply]

lemma edge_clopen (R : V → V → Prop) (v w : V) : IsClopen {x | edge R x v w} := by
  by_cases h : R v w
  · have hp (p : V × V) : IsClopen {x : Config V | x p = true} :=
      (isClopen_discrete {true}).preimage (continuous_apply p)
    simp only [edge,h,true_and,Set.ofPred_or]
    exact (hp _).union (hp _)
  · simp [edge,h,isClopen_empty]

lemma degree_continuous (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    Continuous (fun x => degree e S (edge R x)) := by
  refine continuous_finsetSum _ fun s _ => ?_
  have h := (edge_clopen R (e 1) (e s)).continuous_indicator (continuous_const (y := (1:ℝ)))
  convert h using 1
  ext x
  by_cases hx : edge R x (e 1) (e s) <;> simp [Set.indicator,hx]

/-- No open edge leaves K. This condition depends on just the finite boundary. -/
def trapped (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (K : Finset V) : Set (Config V) :=
  ⋂ v ∈ K, ⋂ s ∈ S, {x | edge R x v (nextVertex e s v) → nextVertex e s v ∈ K}

lemma trapped_clopen (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (K : Finset V) :
    IsClopen (trapped R e S K) := by
  refine isClopen_biInter_finset fun v _ => isClopen_biInter_finset fun s _ => ?_
  by_cases h : nextVertex e s v ∈ K
  · simp [h,isClopen_univ]
  · simp only [h,imp_false]
    exact (edge_clopen _ _ _).compl

lemma mem_trapped (he : cayley R e S) {K : Finset V} {x : Config V} :
    x ∈ trapped R e S K ↔ ∀ v ∈ K, ∀ w, edge R x v w → w ∈ K := by
  simp only [trapped,Set.mem_iInter,Set.mem_ofPred_eq]
  constructor
  · intro h v hv w hw
    let s := (e.symm v)⁻¹ * e.symm w
    have hs : s ∈ S := (he.2.2.2 _ _).mp (by simpa using hw.1)
    have h' := h v hv s hs
    rw [show nextVertex e s v = w by simp [nextVertex,s]] at h'
    exact h' hw
  · exact fun h v hv _ _ => h v hv _

variable [Countable V]

lemma mass_continuous {E : Set (Config V)} (h : IsClopen E) :
    Continuous fun ν : ProbabilityMeasure (Config V) => (ν : Measure (Config V)).real E := by
  let f : C(Config V,ℝ) := ⟨E.indicator 1,h.continuous_indicator continuous_const⟩
  simp_rw [←integral_indicator_one h.isOpen.measurableSet]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

lemma mean_continuous (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    Continuous fun ν : ProbabilityMeasure (Config V) =>
      ∫ x, degree e S (edge R x) ∂(ν : Measure (Config V)) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,degree_continuous R e S⟩ : C(Config V,ℝ))

/-- Invariant configurations with mean degree at most two and
probability at most p times the volume for each finite trap. -/
def feasible (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (p : ℝ)
    (ν : ProbabilityMeasure (Config V)) : Prop :=
  (∀ g, ν.map (transport e g) = ν) ∧
  (∫ x, degree e S (edge R x) ∂(ν : Measure (Config V))) ≤ 2 ∧
  ∀ K : Finset V, e 1 ∈ K → (ν : Measure (Config V)).real (trapped R e S K) ≤ p*K.card

lemma feasible_closed (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    IsClosed {z : ℝ × ProbabilityMeasure (Config V) | feasible R e S z.1 z.2} := by
  unfold feasible
  rw [Set.ofPred_and,Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq
      ((ProbabilityMeasure.continuous_map (transport_continuous e g)).comp continuous_snd)
      continuous_snd
  · exact isClosed_le ((mean_continuous R e S).comp continuous_snd) continuous_const
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun K => ?_
    by_cases h : e 1 ∈ K
    · simp only [h,true_implies]
      exact isClosed_le ((mass_continuous (trapped_clopen R e S K)).comp continuous_snd)
        (continuous_fst.mul continuous_const)
    · simp [h]

/-- Compactness of laws on the product of discrete bit spaces permits p to tend to zero. -/
lemma limit_law (h : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ ν, feasible R e S p ν) :
    ∃ ν, feasible R e S 0 ν := by
  let T := {z : ℝ × ProbabilityMeasure (Config V) | feasible R e S z.1 z.2}
  have hsub : Set.Ioc (0:ℝ) 1 ⊆ Prod.fst '' T := by
    intro p hp
    obtain ⟨ν,hν⟩ := h p hp.1 hp.2
    exact ⟨(p,ν),hν,rfl⟩
  have hc := closure_minimal hsub (isClosedMap_fst_of_compactSpace T (feasible_closed R e S))
  rw [closure_Ioc zero_ne_one] at hc
  obtain ⟨⟨p,ν⟩,hν,hp⟩ := hc (Set.mem_Icc.mpr ⟨le_rfl,zero_le_one⟩)
  exact ⟨ν,(show p = 0 from hp) ▸ (show feasible R e S p ν from hν)⟩

end FiberBound.Interval
