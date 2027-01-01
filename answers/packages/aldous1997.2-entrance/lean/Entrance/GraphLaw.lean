module

public import Entrance.Avoidance

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Avoidance

variable {n : ℕ} {x w : Fin n → ℝ} {q s : ℝ} {ν : SimpleGraph (Fin n) → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a : Ω → Fin n → ℝ}

abbrev Bonds (n : ℕ) := Finset (Fin n × Fin n)
abbrev Outcome (n : ℕ) := SimpleGraph (Fin n) × Part n

/-- A matched pair of exterior tests. The graph test asks for unmarked
vertices D and absent edges H. The clocks on D must exceed w. -/
private structure Exterior (x : Fin n → ℝ) (q s : ℝ) (S D : Part n)
    (H : Bonds n) (w : Fin n → ℝ) : Prop where
  outside : Disjoint D S
  first : ∀ e ∈ H, e.1 ∈ D
  oriented : ∀ e ∈ H, e.swap ∉ H
  nonneg : ∀ i ∈ D, 0 ≤ w i
  exponent : (∑ i ∈ D, (q*x i)*w i) =
    s * (∑ i ∈ D, x i) + q * ∑ e ∈ H, x e.1 * x e.2

variable {S D A : Part n} {H : Bonds n}

private def blocked (D : Part n) (H : Bonds n) (z : Outcome n) :=
  (∀ i ∈ D, i ∉ z.2) ∧ avoidsEdges z.1 H

private def exceed (D : Part n) (w a : Fin n → ℝ) := ∀ i ∈ D, w i < a i

private def extend (x : Fin n → ℝ) (q s : ℝ) (S A : Part n) (w : Fin n → ℝ) :=
  fun i => if i ∈ S \ A then service x q s A else w i

private theorem block_law (hν : EdgeLaw x q ν) (s : ℝ) (D : Part n) (H : Bonds n)
    (ho : ∀ e ∈ H, e.swap ∉ H) :
    markedLaw x s ν (blocked D H) =
      Real.exp (-(s * (∑ i ∈ D, x i) + q * ∑ e ∈ H, x e.1 * x e.2)) := by
  rw [markedLaw, Fintype.sum_prod_type, neg_add, Real.exp_add, ← hν.2 H ho,
    ← draw_avoid, mul_sum]
  apply sum_congr rfl
  intro G _
  by_cases hG : avoidsEdges G H
  · rw [ite_eq_left hG, weight, sum_mul]
    apply sum_congr rfl
    intro M _
    simp [blocked, hG, mul_comm]
  · simp [blocked, hG]

omit [IsProbabilityMeasure μ] in
private theorem exterior_law (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (hc : Exterior x q s S D H w) :
    markedLaw x s ν (blocked D H) = μ.real {ω | exceed D w (a ω)} := by
  rw [block_law hν s D H hc.oriented]
  unfold exceed
  rw [ha.2 D w hc.nonneg, hc.exponent]

private theorem extend_exterior (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s)
    (hc : Exterior x q s S D H w) (hA : A ⊆ S) :
    Exterior x q s A (D ∪ (S \ A)) (H ∪ ((S \ A) ×ˢ A)) (extend x q s S A w) := by
  have hD : Disjoint D (S \ A) := hc.outside.mono_right sdiff_subset
  have hH : Disjoint H ((S \ A) ×ˢ A) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp hD (hc.first e he) (mem_product.mp he').1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hia
    rcases mem_union.mp hi with hid | his
    · exact Finset.disjoint_left.mp hc.outside hid (hA hia)
    · exact (mem_sdiff.mp his).2 hia
  · intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (hc.first e he)
    · exact mem_union_right _ (mem_product.mp he).1
  · intro e he he'
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
    · exact hc.oriented e he he'
    · exact Finset.disjoint_left.mp hc.outside (hc.first e he) (hA (mem_product.mp he').2)
    · exact Finset.disjoint_left.mp hc.outside (hc.first _ he') (hA (mem_product.mp he).2)
    · exact (mem_sdiff.mp (mem_product.mp he).1).2 (mem_product.mp he').2
  · intro i hi
    unfold extend
    split
    · exact service_nonneg hx hq hs _
    · next h => exact hc.nonneg i ((mem_union.mp hi).resolve_right h)
  · rw [sum_union hD, sum_union hD, sum_union hH]
    have ho : (∑ i ∈ D, (q*x i)*extend x q s S A w i) =
        ∑ i ∈ D, (q*x i)*w i := by
      apply sum_congr rfl
      intro i hi
      rw [extend, ite_eq_right (Finset.disjoint_left.mp hD hi)]
    have hi : (∑ i ∈ S \ A, (q*x i)*extend x q s S A w i) =
        (∑ i ∈ S \ A, x i) * (s + q * ∑ j ∈ A, x j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [extend, ite_eq_left hi, service, ← mul_sum]
      field_simp
    rw [ho, hi, hc.exponent, sum_product, ← sum_mul_sum]
    ring

private theorem block_extend (z : Outcome n) :
    blocked D H z ∧ closed (grow z.1 z.2) S A ↔
      blocked (D ∪ (S \ A)) (H ∪ ((S \ A) ×ˢ A)) z := by
  rw [grow_closed]
  simp only [blocked, avoidsEdges, Finset.forall_mem_union]
  tauto

private theorem exceed_extend (hc : Exterior x q s S D H w) (a : Fin n → ℝ) :
    exceed D w a ∧ closed (discover x q s a) S A ↔
      exceed (D ∪ (S \ A)) (extend x q s S A w) a := by
  rw [discover_closed]
  simp only [exceed, Finset.forall_mem_union]
  have ho : ∀ i ∈ D, extend x q s S A w i = w i := by
    intro i hi
    exact ite_eq_right (Finset.disjoint_left.mp (hc.outside.mono_right
      (show S \ A ⊆ S from sdiff_subset)) hi)
  have hi : ∀ i ∈ S \ A, extend x q s S A w i = service x q s A :=
    fun _ h => ite_eq_left h
  exact ⟨fun h => ⟨fun i hid => (ho i hid).symm ▸ h.1 i hid,
      fun i his => (hi i his).symm ▸ h.2 i his⟩,
    fun h => ⟨fun i hid => (ho i hid) ▸ h.1 i hid, fun i his => (hi i his) ▸ h.2 i his⟩⟩

private theorem law_induction (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s)
    (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a) (S : Part n) :
    ∀ (D : Part n) (H : Bonds n) (w : Fin n → ℝ), Exterior x q s S D H w →
    ∀ A ⊆ S, markedLaw x s ν (fun z => blocked D H z ∧ least (grow z.1 z.2) S = A) =
      μ.real {ω | exceed D w (a ω) ∧ least (discover x q s (a ω)) S = A} := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro D H w hc A hA
    let U B := markedLaw x s ν (fun z => blocked D H z ∧ least (grow z.1 z.2) S = B)
    let V B := μ.real {ω | exceed D w (a ω) ∧ least (discover x q s (a ω)) S = B}
    have hproper : ∀ B, B ⊂ S → U B = V B := by
      intro B hb
      have hBS := (Finset.ssubset_iff_subset_ne.mp hb).1
      have h := ih B hb _ _ _ (extend_exterior hx hq hs hc hBS) B Subset.rfl
      refine Eq.trans ?_ (Eq.trans h ?_)
      · apply weight_congr (fun z : Outcome n => ν z.1 * draw x s z.2)
        intro z
        rw [least_eq (grow_mono _ _) hBS, ← and_assoc, block_extend]
      · apply congrArg μ.real
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [least_eq (discover_mono hx hq s _) hBS, ← and_assoc, exceed_extend hc]
    by_cases he : A = S
    · rw [he]
      apply full_weight (u := U) (v := V) S _ hproper
      have hU : ∑ B ∈ S.powerset, U B = markedLaw x s ν (blocked D H) := by
        let b := fun z : Outcome n => ν z.1 * draw x s z.2
        let f := fun z : Outcome n => least (grow z.1 z.2) S
        change (∑ B ∈ S.powerset, weight b (fun z => blocked D H z ∧ f z = B)) = _
        rw [weight_partition]
        apply weight_congr
        intro z
        exact and_iff_left (mem_powerset.mpr (least_sub _ _))
      have hV : ∑ B ∈ S.powerset, V B = μ.real {ω | exceed D w (a ω)} := by
        let E := {ω | exceed D w (a ω)}
        let g := fun ω => least (discover x q s (a ω)) S
        change (∑ B ∈ S.powerset, μ.real {ω | ω ∈ E ∧ g ω = B}) = _
        rw [law_partition μ E (measurable_survive ha _ _) g (measurable_least hx hq ha s S)]
        apply congrArg μ.real
        exact Set.ext fun ω => and_iff_left (mem_powerset.mpr (least_sub _ _))
      exact hU.trans ((exterior_law hν ha hc).trans hV.symm)
    · exact hproper A (Finset.ssubset_iff_subset_ne.mpr ⟨hA, he⟩)

end Avoidance

open Avoidance

/-- The reached vertex set has the law of the arrivals by the stopping time.
See `lem:marked-subset`. -/
theorem markedSubsetLaw (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) (S : Finset (Fin n)) :
    markedLaw x s ν (fun z => reached z.1 z.2 = S) =
      μ.real {ω | marked (a ω) (stopTime x q s (a ω)) = S} := by
  have hc : Exterior x q s univ ∅ ∅ (fun _ => 0) := by
    constructor <;> simp
  have h := law_induction hx hq hs hν ha univ _ _ _ hc S (subset_univ S)
  have he : ∀ ω, least (discover x q s (a ω)) univ = marked (a ω) (stopTime x q s (a ω)) :=
    fun ω => (stop_least hx hq hs (htie ω)).1
  simpa [blocked, avoidsEdges, exceed, graph_least, he] using h

/-- The shifted queue time has the law of the mass reached from independent marks.
See `lem:graph-queue`. -/
theorem graphQueue (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) :
    ∀ u, μ.real {ω | stopTime x q s (a ω) - s/q ≤ u} = graphCDF x s ν u := by
  let r := fun z : Outcome n => reached z.1 z.2
  let b := fun z : Outcome n => ν z.1 * draw x s z.2
  let g := fun ω => marked (a ω) (stopTime x q s (a ω))
  have hg : ∀ A, MeasurableSet {ω | g ω = A} := by
    have he : g = fun ω => least (discover x q s (a ω)) univ :=
      funext fun ω => (stop_least hx hq hs (htie ω)).1.symm
    rw [he]
    exact measurable_least hx hq ha s _
  intro u
  let T := univ.filter fun A : Part n => (∑ i ∈ A, x i) ≤ u
  have he : {ω | stopTime x q s (a ω) - s/q ≤ u} = {ω | g ω ∈ T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, T, mem_filter, mem_univ, true_and]
    rw [(stop_least hx hq hs (htie ω)).2]
  have he' : graphCDF x s ν u = weight b (fun z => r z ∈ T) := by
    apply weight_congr b
    intro z
    simp [T, r]
  rw [he, he', ← law_fibers μ g hg T, ← weight_fibers b r T]
  exact sum_congr rfl fun S _ => (markedSubsetLaw n x q s ν Ω μ a hx hq hs hν ha htie S).symm

theorem graphClockFacts {n : ℕ} {x : Fin n → ℝ} {q s K : ℝ} {ν : SimpleGraph (Fin n) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν)
    (hclock : ClockEstimate x q s K) : ClockFacts x q s K (graphCDF x s ν) := by
  obtain ⟨Ω, mΩ, μ, hμ, a, e, ha, htie, herr, hi, he⟩ := hclock
  refine ⟨Ω, mΩ, μ, hμ, a, e, ?_, graphQueue n x q s ν Ω μ a hx hq hs hν ha htie, htie,
    clock_draw ha, herr, hi, he⟩
  let g := fun ω => least (discover x q s (a ω)) univ
  have h : (fun ω => stopTime x q s (a ω) - s/q) = fun ω => ∑ i ∈ g ω, x i := by
    funext ω
    unfold g
    rw [(stop_least hx hq hs (htie ω)).1, (stop_least hx hq hs (htie ω)).2]
  rw [h]
  exact measurable_on_fibers g (measurable_least hx hq ha s _) (fun S => ∑ i ∈ S, x i)

end Entrance
