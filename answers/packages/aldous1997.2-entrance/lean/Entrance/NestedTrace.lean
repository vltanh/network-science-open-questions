module

public import Entrance.ForwardBase
public import Entrance.GraphLaw

@[expose] public section

namespace Entrance.Forward.Nested

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

variable {m n : ℕ} {x : Row n} {q : ℝ} {s : Row m}
    {S A : Part n} {J : Part m} {l : Fin m} {T : Fin m → Part n}

/-- The restrictions of a family of explorations to an index set of levels. -/
def prescribed (F : Fin m → Part n → Part n) (S : Part n) (J : Part m)
    (T : Fin m → Part n) : Prop :=
  ∀ j ∈ J, least (F j) S = T j

def graphStep (G : SimpleGraph (Fin n)) (s : Row m) (a : Row n) (j : Fin m) :=
  grow G (marked a (s j))

def queueStep (x : Row n) (q : ℝ) (s : Row m) (a : Row n) (j : Fin m) :=
  discover x q (s j) a

lemma least_restrict {f : Part n → Part n} (hf : Monotone f) (h : A ⊆ S)
    (hc : closed f S A) : least f S = least f A := by
  apply Subset.antisymm
  · apply least_le ((least_sub _ _).trans h)
    intro i hi hfi
    obtain ⟨his,hil⟩ := mem_sdiff.mp hi
    by_cases ha : i ∈ A
    · exact closed_least hf A i (mem_sdiff.mpr ⟨ha,hil⟩) hfi
    exact hc i (mem_sdiff.mpr ⟨his,ha⟩) (hf (least_sub f A) hfi)
  apply least_le (least_le h hc)
  intro i hi
  obtain ⟨hia,hil⟩ := mem_sdiff.mp hi
  exact closed_least hf S i (mem_sdiff.mpr ⟨h hia,hil⟩)

lemma prescribed_restrict {F : Fin m → Part n → Part n} (hf : ∀ j, Monotone (F j))
    (hl : l ∈ J) (hmax : ∀ j ∈ J, F j ≤ F l) (hT : T l ⊆ S) :
    prescribed F S J T ↔ closed (F l) S (T l) ∧ prescribed F (T l) J T := by
  have hr (hc : closed (F l) S (T l)) (j) (hj : j ∈ J) :
      least (F j) S = least (F j) (T l) :=
    least_restrict (hf j) hT (fun i hi hi' => hc i hi (hmax j hj _ hi'))
  constructor
  · intro h
    have hc := ((least_eq (hf l) hT).mp (h l hl)).1
    exact ⟨hc,fun j hj => (hr hc j hj).symm.trans (h j hj)⟩
  rintro ⟨hc,h⟩ j hj
  exact (hr hc j hj).trans (h j hj)

lemma graph_restrict (G : SimpleGraph (Fin n)) (a : Row n) (hl : l ∈ J)
    (hmax : ∀ j ∈ J, s j ≤ s l) (hT : T l ⊆ S) :
    prescribed (graphStep G s a) S J T ↔
      closed (graphStep G s a l) S (T l) ∧ prescribed (graphStep G s a) (T l) J T := by
  apply prescribed_restrict (fun _ => grow_mono _ _) hl _ hT
  intro j hj B i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hi).2 with he|he
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans (hmax j hj)⟩)
  exact Or.inr he

lemma queue_restrict (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (a : Row n) (hl : l ∈ J)
    (hmax : ∀ j ∈ J, s j ≤ s l) (hT : T l ⊆ S) :
    prescribed (queueStep x q s a) S J T ↔
      closed (queueStep x q s a l) S (T l) ∧ prescribed (queueStep x q s a) (T l) J T := by
  apply prescribed_restrict (fun _ => discover_mono hx hq _ _) hl _ hT
  intro j hj B i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans
    (div_le_div_of_nonneg_right (add_le_add_left (hmax j hj) _) hq.le)⟩

lemma prescribe_one (F : Fin m → Part n → Part n) (S : Part n) (hl : l ∈ J)
    (T : Fin m → Part n) (A : Part n) :
    prescribed F S J (Function.update T l A) ↔
      prescribed F S (J.erase l) T ∧ least (F l) S = A := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h l hl⟩
    intro j hj
    obtain ⟨hjl,hj⟩ := mem_erase.mp hj
    simpa only [Function.update_of_ne hjl] using h j hj
  rintro ⟨h,he⟩ j hj
  by_cases hjl : j = l
  · subst j
    simpa using he
  rw [Function.update_of_ne hjl]
  exact h j (mem_erase.mpr ⟨hjl,hj⟩)

variable {Ω : Type} [MeasurableSpace Ω] {I K : Type} [Fintype I]

lemma fiber_post {g : Ω → I} (hg : ∀ i, MeasurableSet {ω | g ω = i})
    (f : I → K) (k : K) : MeasurableSet {ω | f (g ω) = k} := by
  have he : {ω | f (g ω) = k} = ⋃ i : I, ⋃ (_ : f i = k), {ω | g ω = i} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hg i

lemma arrival_fibers (s : Row m) (j : Fin m) (M : Part n) :
    MeasurableSet {a : Row n | marked a (s j) = M} := by
  have h : ∀ a : Row n, marked a (s j) = M ↔ ∀ i, a i ≤ s j ↔ i ∈ M := by
    intro a
    simp [Finset.ext_iff,marked]
  simp_rw [h,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_pi_apply i) measurable_const).iff (MeasurableSet.const _)

lemma measured_graph (G : SimpleGraph (Fin n)) (s : Row m) (S : Part n) (j : Fin m) (A : Part n) :
    MeasurableSet {a | least (graphStep G s a j) S = A} := by
  exact fiber_post (arrival_fibers s j) (fun M => least (grow G M) S) A

lemma law_clocks (hx : ∀ i, 0 < x i) (hq : 0 < q) :
    ClockLaw x q (clocks (fun i => q*x i)) id :=
  ⟨fun i => measurable_pi_apply i,fun D w hw =>
    joint_survival (fun i => mul_pos hq (hx i)) D w hw⟩

lemma measured_queue (hx : ∀ i, 0 < x i) (hq : 0 < q) (s : Row m) (S : Part n)
    (j : Fin m) (A : Part n) :
    MeasurableSet {a | least (queueStep x q s a j) S = A} :=
  measurable_least (fun i => (hx i).le) hq (law_clocks hx hq) _ _ _

lemma measured_trace {F : Ω → Fin m → Part n → Part n}
    (hm : ∀ j A, MeasurableSet {ω | least (F ω j) S = A})
    (J : Part m) (T : Fin m → Part n) : MeasurableSet {ω | prescribed (F ω) S J T} := by
  unfold prescribed
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (MeasurableSet.const _).imp (hm j (T j))

lemma trace_partition (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Ω → Prop} (he : MeasurableSet {ω | E ω})
    {F : Ω → Fin m → Part n → Part n}
    (hm : ∀ j A, MeasurableSet {ω | least (F ω j) S = A}) (hl : l ∈ J) (T : Fin m → Part n) :
    (∑ A ∈ S.powerset, μ.real {ω | E ω ∧ prescribed (F ω) S J (Function.update T l A)}) =
      μ.real {ω | E ω ∧ prescribed (F ω) S (J.erase l) T} := by
  let P := {ω | E ω ∧ prescribed (F ω) S (J.erase l) T}
  have hp : MeasurableSet P := he.inter (measured_trace hm _ _)
  simp_rw [prescribe_one _ _ hl,← and_assoc]
  change (∑ A ∈ S.powerset, μ.real {ω | ω ∈ P ∧ least (F ω l) S = A}) = _
  rw [law_partition μ P hp (fun ω => least (F ω l) S) (hm l)]
  apply congrArg μ.real
  exact Set.ext fun ω => and_iff_left (mem_powerset.mpr (least_sub _ _))

end

end Entrance.Forward.Nested
