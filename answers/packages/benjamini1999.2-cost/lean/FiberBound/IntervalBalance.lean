module

public import FiberBound.IntervalArrow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Renewal

variable {G V Ω : Type} [Group G]
variable {R B : V → V → Prop} {M : V → Prop} {e : G ≃ V} {S : Finset G}

/-- Bonds obtained by forgetting the arrow directions. -/
def bonds (D : V → V → Prop) (v w : V) := D v w ∨ D w v

lemma degree_nonneg (e : G ≃ V) (S : Finset G) (B : V → V → Prop) : 0 ≤ degree e S B :=
  sum_nonneg fun _ _ => by split <;> norm_num

lemma arrow_degree (e : G ≃ V) (S : Finset G) (B : V → V → Prop) (M : V → Prop) :
    degree e S (arrow e S B M) =
      if (choices e S B M (e 1)).Nonempty then 1 else 0 := by
  let K := choices e S B M (e 1)
  by_cases h : K.Nonempty
  · have hs : pick K ∈ S := (mem_filter.mp (pick_mem h)).1
    change (∑ s ∈ S, if arrow e S B M (e 1) (e s) then (1:ℝ) else 0) = if K.Nonempty then 1 else 0
    rw [ite_eq_left h,sum_eq_single_of_mem (pick K) hs]
    · rw [ite_eq_left (show arrow e S B M (e 1) (e (pick K)) from ⟨h,by simp [nextVertex,K]⟩)]
    · intro s _ hne
      refine ite_eq_right fun ha => hne ?_
      exact e.injective (by simpa [nextVertex,K] using ha.2.symm)
  · simp [degree,arrow,show ¬(choices e S B M (e 1)).Nonempty from h]

lemma degree_bonds {D : V → V → Prop} (e : G ≃ V) (S : Finset G)
    (ha : ∀ v w, D v w → ¬D w v) :
    degree e S (bonds D) = degree e S D + degree e S (flip D) := by
  unfold degree
  rw [←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : D (e 1) (e s)
  · simp [bonds,h,ha _ _ h,flip]
  · by_cases h' : D (e s) (e 1) <;> simp [bonds,h,h',flip]

def flag (r : ℝ) (η : V → ℝ) (v : V) := η v < 1-r

def point (e : G ≃ V) (S : Finset G) (B : V → V → Prop) (r : ℝ) (η : V → ℝ) :=
  arrow e S B (flag r η)

lemma flag_meas (r : ℝ) (v : V) : Measurable (fun η => flag r η v) :=
  measurableSet_setOfPred.mp (measurableSet_lt (measurable_pi_apply _) measurable_const)

lemma flag_move (r : ℝ) (π : Equiv.Perm V) (η : V → ℝ) (v : V) :
    flag r (actOnLabels π η) (π v) ↔ flag r η v := by simp only [flag,apply_label]

lemma point_meas [Countable V] (e : G ≃ V) (S : Finset G) (B : V → V → Prop)
    (r : ℝ) (v w : V) : MeasurableSet {η | point e S B r η v w} :=
  arrow_meas (D := fun _ => B) (fun _ _ => measurableSet_setOfPred.mpr measurable_const)
    (flag_meas r) e S v w

lemma point_move {B' : V → V → Prop} (e : G ≃ V) (S : Finset G) (g : G)
    (hb : ∀ v w, B' (move e g v) (move e g w) ↔ B v w) (r : ℝ) (η : V → ℝ) (v w : V) :
    point e S B' r (actOnLabels (move e g) η) (move e g v) (move e g w) ↔
      point e S B r η v w :=
  arrow_move e S g hb (flag_move r _ η) v w

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → V → V → Prop}

def stationary (e : G ≃ V) (μ : Measure Ω) (D : Ω → V → V → Prop) : Prop :=
  ∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
    ∀ ω v w, D (τ ω) (move e g v) (move e g w) ↔ D ω v w

lemma balance (he : cayley R e S) (hm : ∀ v w, MeasurableSet {ω | D ω v w})
    (hs : stationary e μ D) :
    (∫ ω, degree e S (flip (D ω)) ∂μ) = ∫ ω, degree e S (D ω) ∂μ := by
  have hi (v w : V) : Integrable (fun ω => if D ω v w then (1:ℝ) else 0) μ := by
    have h : Measurable (fun ω => if D ω v w then (1:ℝ) else 0) :=
      Measurable.ite (hm v w) measurable_const measurable_const
    exact Integrable.of_bound h.aestronglyMeasurable 1 (.of_forall (fun _ => by split <;> simp))
  unfold degree flip
  rw [integral_finsetSum S (fun s _ => hi (e s) (e 1)),
    integral_finsetSum S (fun s _ => hi (e 1) (e s))]
  refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) he.2.1 he.2.1
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) fun s _ => ?_
  obtain ⟨τ,hτ,h⟩ := hs s
  rw [← hτ.integral_comp' (fun ω => if D ω (e s) (e 1) then (1:ℝ) else 0)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hv := h ω (e 1) (e s⁻¹)
  simp only [move_apply,Equiv.symm_apply_apply,mul_one,mul_inv_cancel] at hv
  simp only [hv]

lemma double_degree (he : cayley R e S) (hm : ∀ v w, MeasurableSet {ω | D ω v w})
    (hs : stationary e μ D) (ha : ∀ ω v w, D ω v w → ¬ D ω w v) :
    (∫ ω, degree e S (bonds (D ω)) ∂μ) = 2 * ∫ ω, degree e S (D ω) ∂μ := by
  simp_rw [degree_bonds e S (ha _)]
  have hr : ∀ v w, MeasurableSet {ω | flip (D ω) v w} := fun _ _ => hm _ _
  rw [integral_add (degree_int hm e S) (degree_int hr e S),balance he hm hs,two_mul]

end FiberBound.Interval
