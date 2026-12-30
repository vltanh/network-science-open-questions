module

public import FiberBound.TransferGain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open MeasureTheory

abbrev Draw (G : Type) := (G → ℝ) × (G → ℝ)
abbrev prob (G : Type) := (priorities G).prod (priorities G)

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def relabel (g : G) : Draw G ≃ᵐ Draw G :=
  (actOnLabels (Equiv.mulLeft g)).prodCongr (actOnLabels (Equiv.mulLeft g))

lemma preserve (g : G) : MeasurePreserving (relabel g) (prob G) (prob G) :=
  (priority_move _).prod (priority_move _)

/-- A partial assignment stores unassigned vertices as marked singleton cells. -/
structure State (e : G ≃ V) where
  cell : Draw G → V → Finset V
  late : Draw G → V → Prop
  part : ∀ z, cells (cell z)
  read : readable cell
  meas : ∀ v, Measurable fun z => late z v
  cell_move : ∀ g z v, cell (relabel g z) (move e g v) =
    (cell z v).map (move e g).toEmbedding
  late_move : ∀ g z v, late (relabel g z) (move e g v) ↔ late z v
  single : ∀ z v, late z v → cell z v = {v}

lemma mean_map (he : cayley R e S) (g : G) (K : Finset V) :
    meanCell (induced R) (K.map (move e g).toEmbedding) = meanCell (induced R) K := by
  rw [meanCell,meanCell,card_map,sum_map]
  simp only [Equiv.toEmbedding_apply,induced_map _ (he.move_iff g)]

lemma mean_single (he : cayley R e S) (v : V) :
    meanCell (induced R) {v} = 0 := by
  obtain ⟨x,rfl⟩ := e.surjective v
  simp [meanCell,induced,he.2.2.2,he.1]

namespace State

variable (A : State e)

def weight (z : Draw G) (v : V) : ℝ := if A.late z v then 1 else 0

def degree (R : V → V → Prop) (z : Draw G) : ℝ :=
  induced R (A.cell z (e 1)) (e 1)

def score (R : V → V → Prop) : ℝ := ∫ z, A.degree R z ∂prob G

def mass : ℝ := (prob G).real {z | A.late z (e 1)}

/-- Each unassigned vertex carries credit for an undirected edge. -/
def value (R : V → V → Prop) : ℝ := A.score R + 2 * A.mass

lemma score_mem (R : V → V → Prop) : A.score R ∈ lawScores R e :=
  ⟨Draw G,inferInstance,prob G,A.cell,inferInstance,A.part,A.read,
    fun g => ⟨_,preserve g,A.cell_move g⟩,rfl⟩

lemma degree_int (he : cayley R e S) : Integrable (A.degree R) (prob G) :=
  A.read.int (e 1) (fun K => induced R K (e 1)) _ (fun _ => he.bound _ _)

lemma weight_int (v : V) : Integrable (fun z => A.weight z v) (prob G) := by
  have hm : Measurable (fun z => A.weight z v) :=
    Measurable.ite (measurableSet_setOfPred.mpr (A.meas v)) measurable_const measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
  unfold weight
  split <;> simp

lemma weight_mean (g : G) : (∫ z, A.weight z (e g) ∂prob G) = A.mass := by
  rw [← (preserve g).integral_comp' (fun z => A.weight z (e g)),mass,
    ← integral_indicator_one (measurableSet_setOfPred.mpr (A.meas (e 1)))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h : move e g (e 1) = e g := by simp [move_apply]
  simp only [weight,←h,A.late_move,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]

/-- Sending the root degree uniformly over its cell gives the mean cell score. -/
lemma score_mean [Countable V] (he : cayley R e S) :
    A.score R = ∫ z, meanCell (induced R) (A.cell z (e 1)) ∂prob G := by
  have hout := expected_share (μ := prob G) A.part A.read (e 1)
    (fun K _ => induced R K (e 1)) S.card (fun _ _ _ => he.bound _ _)
  have hin := expected_share (μ := prob G) A.part A.read (e 1)
    (induced R) S.card (fun _ w _ => he.bound _ w)
  have heq (z : Draw G) : meanCell (fun K _ => induced R K (e 1)) (A.cell z (e 1)) =
      induced R (A.cell z (e 1)) (e 1) :=
    mean_const _ ((A.part z).card_pos _)
  simp_rw [heq] at hout
  unfold score degree
  rw [← hout.tsum_eq, ← hin.tsum_eq, ← e.tsum_eq,
    ← (Equiv.trans (Equiv.inv G) e).tsum_eq
      (fun v => ∫ z, share (induced R) (A.cell z (e 1)) v ∂prob G)]
  refine tsum_congr fun g => ?_
  change _ = ∫ z, share (induced R) (A.cell z (e 1)) (e g⁻¹) ∂prob G
  rw [← (preserve g⁻¹).integral_comp' (fun z => share (induced R) (A.cell z (e 1)) (e g⁻¹))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hu : move e g⁻¹ (e g) = e 1 := by simp [move_apply]
  have hv : move e g⁻¹ (e 1) = e g⁻¹ := by simp [move_apply]
  dsimp only
  conv_rhs => rw [← hv]; enter [2]; rw [← hu]
  rw [A.cell_move,share,share,induced_map _ (he.move_iff _),card_map]
  simp only [mem_map_equiv,Equiv.symm_apply_apply]
  by_cases hx : e g ∈ A.cell z (e 1)
  · rw [ite_eq_left hx, ite_eq_left (((A.part z).mem_iff _ _).mp hx), (A.part z).2 _ _ hx]
  · rw [ite_eq_right hx, ite_eq_right (mt ((A.part z).mem_iff _ _).mpr hx)]

def credit (R : V → V → Prop) (z : Draw G) : ℝ :=
  meanCell (induced R) (A.cell z (e 1)) + 2 * A.weight z (e 1)

lemma credit_int (he : cayley R e S) : Integrable (A.credit R) (prob G) :=
  (A.read.int (e 1) (meanCell (induced R)) S.card
    (fun z => mean_bounded _ _ (fun K v _ => he.bound K v) ((A.part z).card_pos _))).add
    ((A.weight_int (e 1)).const_mul _)

lemma value_mean [Countable V] (he : cayley R e S) :
    A.value R = ∫ z, A.credit R z ∂prob G := by
  have hi := A.read.int (μ := prob G) (e 1) (meanCell (induced R)) S.card
    (fun z => mean_bounded _ _ (fun K v _ => he.bound K v) ((A.part z).card_pos _))
  rw [value,A.score_mean he,←A.weight_mean 1,←integral_const_mul,
    ←integral_add hi ((A.weight_int _).const_mul _)]
  rfl

end State
end FiberBound.Growth
