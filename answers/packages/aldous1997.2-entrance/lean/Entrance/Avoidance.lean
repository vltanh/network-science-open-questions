module

public import Entrance.Graph

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Avoidance

variable {I J : Type} [Fintype I] {n : ℕ}

def weight (w : I → ℝ) (P : I → Prop) := ∑ i, if P i then w i else 0

theorem weight_congr (w : I → ℝ) {P Q : I → Prop} (h : ∀ i, P i ↔ Q i) :
    weight w P = weight w Q := by
  rw [show P = Q from funext fun i => propext (h i)]

theorem weight_partition (w : I → ℝ) (P : I → Prop) (f : I → J) (S : Finset J) :
    (∑ j ∈ S, weight w (fun i => P i ∧ f i = j)) =
      weight w (fun i => P i ∧ f i ∈ S) := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : P i
  · simp [hi]
  · simp [hi]

theorem weight_fibers (w : I → ℝ) (f : I → J) (S : Finset J) :
    (∑ j ∈ S, weight w (fun i => f i = j)) = weight w (fun i => f i ∈ S) := by
  simpa using weight_partition w (fun _ => True) f S

theorem weight_eval [Fintype J] (w : I → ℝ) (f : I → J) (g : J → ℝ) :
    (∑ j, weight w (fun i => f i = j) * g j) = ∑ i, w i * g (f i) := by
  unfold weight
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

theorem draw_avoid (x : I → ℝ) (s : ℝ) (D : Finset I) :
    weight (draw x s) (fun M => ∀ i ∈ D, i ∉ M) = Real.exp (-(s * ∑ i ∈ D, x i)) := by
  let b := fun i => Real.exp (-(s*x i))
  let a := fun i => if i ∈ D then 0 else 1 - b i
  have h : weight (draw x s) (fun M => ∀ i ∈ D, i ∉ M) = ∏ i, (a i + b i) := by
    rw [Fintype.prod_add]
    apply sum_congr rfl
    intro M _
    by_cases hm : ∀ i ∈ D, i ∉ M
    · rw [ite_eq_left hm]
      unfold draw
      congr 1
      exact prod_congr rfl fun i hi => (ite_eq_right (fun hid => hm i hid hi)).symm
    · rw [ite_eq_right hm]
      push Not at hm
      obtain ⟨i, hi, him⟩ := hm
      rw [prod_eq_zero him (show a i = 0 by simp [a, hi]), zero_mul]
  have ha : ∀ i, a i + b i = if i ∈ D then b i else 1 := by
    intro i
    unfold a
    split <;> ring
  simp_rw [h, ha, prod_ite_mem, univ_inter, mul_sum, ← sum_neg_distrib, Real.exp_sum]
  rfl

theorem draw_subset [DecidableEq I] (x : I → ℝ) (s : ℝ) (D : Finset I) :
    weight (draw x s) (fun M => M ⊆ D) = Real.exp (-(s * ∑ i ∈ Dᶜ, x i)) := by
  rw [← draw_avoid]
  apply weight_congr
  intro M
  constructor
  · exact fun h i hi him => (mem_compl.mp hi) (h him)
  · intro h i him
    by_contra hin
    exact h i (mem_compl.mpr hin) him

/-- The mass of the full set follows by subtracting all proper subsets. -/
theorem full_weight {u v : Part n → ℝ} (S : Part n)
    (hsum : ∑ A ∈ S.powerset, u A = ∑ A ∈ S.powerset, v A)
    (h : ∀ A, A ⊂ S → u A = v A) : u S = v S := by
  have hm := mem_powerset.mpr (show S ⊆ S from Subset.rfl)
  have he : ∑ A ∈ S.powerset.erase S, u A = ∑ A ∈ S.powerset.erase S, v A := by
    apply sum_congr rfl
    intro A hA
    obtain ⟨hne, hA⟩ := mem_erase.mp hA
    exact h A (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hA, hne⟩)
  rw [← sum_erase_add _ _ hm, ← sum_erase_add _ v hm, he] at hsum
  exact add_left_cancel hsum

theorem invert_weights {u v : Part n → ℝ}
    (h : ∀ S : Part n, ∑ A ∈ S.powerset, u A = ∑ A ∈ S.powerset, v A) (S : Part n) :
    u S = v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih => exact full_weight S (h S) ih

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem law_partition (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E)
    (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j}) (S : Finset J) :
    (∑ j ∈ S, μ.real {ω | ω ∈ E ∧ g ω = j}) = μ.real {ω | ω ∈ E ∧ g ω ∈ S} := by
  let A j := {ω | ω ∈ E ∧ g ω = j}
  have hd : (↑S : Set J).PairwiseDisjoint A := by
    rw [Set.pairwiseDisjoint_iff]
    rintro i _ j _ ⟨ω, hi, hj⟩
    exact hi.2.symm.trans hj.2
  have hm : ∀ j ∈ S, MeasurableSet (A j) := fun j _ => hE.inter (hg j)
  have he : (⋃ j ∈ S, A j) = {ω | ω ∈ E ∧ g ω ∈ S} := by
    ext ω
    constructor
    · intro h
      obtain ⟨j, hj, hω⟩ := Set.mem_iUnion₂.mp h
      exact ⟨hω.1, hω.2.symm ▸ hj⟩
    · intro h
      exact Set.mem_iUnion₂.mpr ⟨g ω, h.2, h.1, rfl⟩
  rw [← he, measureReal_biUnion_finset hd hm]

theorem law_fibers (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → J)
    (hg : ∀ j, MeasurableSet {ω | g ω = j}) (S : Finset J) :
    (∑ j ∈ S, μ.real {ω | g ω = j}) = μ.real {ω | g ω ∈ S} := by
  simpa using law_partition μ Set.univ MeasurableSet.univ g hg S

theorem measurable_on_fibers [Fintype J] (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j})
    (b : J → ℝ) : Measurable (fun ω => b (g ω)) := by
  intro U _
  let S := univ.filter (fun j => b j ∈ U)
  have he : (fun ω => b (g ω)) ⁻¹' U = ⋃ j ∈ S, {ω | g ω = j} := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion₂.mpr ⟨g ω, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    · intro h
      obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp h
      change b (g ω) ∈ U
      rw [show g ω = j from hj']
      exact (mem_filter.mp hj).2
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hg j

variable {x : Fin n → ℝ} {a : Ω → Fin n → ℝ} {q s : ℝ}

theorem measurable_survive (ha : ClockLaw x q μ a) (D : Part n) (w : Fin n → ℝ) :
    MeasurableSet {ω | ∀ i ∈ D, w i < a ω i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (MeasurableSet.const _).imp (measurableSet_lt measurable_const (ha.1 i))

theorem measurable_least (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (ha : ClockLaw x q μ a)
    (s : ℝ) (S A : Part n) :
    MeasurableSet {ω | least (discover x q s (a ω)) S = A} := by
  let F ω := discover x q s (a ω)
  have hm : ∀ B : Part n, MeasurableSet {ω | closed (F ω) S B} := by
    intro B
    simp_rw [F, discover_closed]
    exact measurable_survive ha _ _
  have he : ∀ ω, least (F ω) S = A ↔ A ⊆ S ∧ closed (F ω) S A ∧
      ∀ B ⊆ S, closed (F ω) S B → A ⊆ B := by
    intro ω
    constructor
    · rintro rfl
      exact ⟨least_sub _ _, closed_least (discover_mono hx hq s _) _,
        fun _ hB hc => least_le hB hc⟩
    · rintro ⟨h, hc, hmin⟩
      exact Subset.antisymm (least_le h hc)
        (hmin _ (least_sub _ _) (closed_least (discover_mono hx hq s _) _))
  change MeasurableSet {ω | least (F ω) S = A}
  simp_rw [he, Set.ofPred_and]
  refine (MeasurableSet.const _).inter ((hm A).inter ?_)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun B =>
    (MeasurableSet.const _).imp ((hm B).imp (MeasurableSet.const _))

theorem measurable_marked (ha : ClockLaw x q μ a) (w : ℝ) (S : Part n) :
    MeasurableSet {ω | marked (a ω) w = S} := by
  have he : ∀ ω, marked (a ω) w = S ↔ ∀ i, (a ω i ≤ w ↔ i ∈ S) := by
    intro ω
    simp [Finset.ext_iff, marked]
  simp_rw [he, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (ha.1 i) measurable_const).iff (MeasurableSet.const _)

theorem clock_draw [IsProbabilityMeasure μ] (ha : ClockLaw x q μ a) (w : ℝ) (hw : 0 ≤ w) (S : Part n) :
    μ.real {ω | marked (a ω) w = S} = draw x (q*w) S := by
  refine invert_weights (u := fun A => μ.real {ω | marked (a ω) w = A})
    (v := draw x (q*w)) ?_ S
  intro T
  rw [law_fibers μ (fun ω => marked (a ω) w) (measurable_marked ha w)]
  have he : {ω | marked (a ω) w ∈ T.powerset} = {ω | ∀ i ∈ Tᶜ, w < a ω i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_powerset]
    constructor
    · intro h i hi
      exact lt_of_not_ge fun hle =>
        mem_compl.mp hi (h (mem_filter.mpr ⟨mem_univ _, hle⟩))
    · intro h i hi
      by_contra hn
      exact (h i (mem_compl.mpr hn)).not_ge (mem_filter.mp hi).2
  rw [he, ha.2 _ (fun _ => w) (fun _ _ => hw), ← univ_inter T.powerset, ← sum_ite_mem]
  have hh : (∑ A, if A ∈ T.powerset then draw x (q*w) A else 0) =
      weight (draw x (q*w)) (fun A => A ⊆ T) := by
    unfold weight
    apply sum_congr rfl
    intro A _
    by_cases h : A ⊆ T <;> simp [h]
  rw [hh, draw_subset]
  apply congrArg (fun y : ℝ => Real.exp (-y))
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end Avoidance

end Entrance
