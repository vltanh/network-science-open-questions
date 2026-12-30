module

public import FiberBound.GrowthState

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open MeasureTheory

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Extra credit per vertex obtained from a cell of high mean degree. -/
def surplus (R : V → V → Prop) (F : Finset V) : ℝ :=
  max 0 (meanCell (induced R) F - 2)

namespace State

variable (A : State e) (he : cayley R e S) {F : Finset V} (hF : F.Nonempty)

def eligible (R : V → V → Prop) (z : Draw G) (K : Finset V) : Prop :=
  2 < meanCell (induced R) K ∧ ∀ w ∈ K, A.late z w

include he in
lemma eligible_move (g : G) (z : Draw G) (K : Finset V) :
    A.eligible R (relabel g z) (K.map (move e g).toEmbedding) ↔ A.eligible R z K := by
  simp only [eligible,mean_map he]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h v hv => (A.late_move g z v).mp (h _ (mem_map.mpr ⟨v,hv,rfl⟩))
  · intro h w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    exact (A.late_move _ _ _).mpr (h v hv)

def takeCell (R : V → V → Prop) (F : Finset V) (z : Draw G) (v : V) : Finset V :=
  let D := sample e F z.2 v
  if A.eligible R z D then D else A.cell z v

include hF in
lemma take_part (R : V → V → Prop) (z : Draw G) : cells (A.takeCell R F z) := by
  have hd := sample_cells e hF z.2
  refine ⟨fun v => ?_,fun v w h => ?_⟩
  · simp only [takeCell]
    split
    · exact hd.1 _
    · exact (A.part z).1 _
  simp only [takeCell] at h ⊢
  split at h
  · rename_i hv
    rw [hd.2 _ _ h,ite_eq_left hv,ite_eq_left hv]
  · rename_i hn
    have hw : ¬ A.eligible R z (sample e F z.2 w) := by
      intro hw
      have hl := hw.2 w (hd.1 _)
      have heq := ((A.part z).mem_iff _ _).mp h
      rw [A.single _ _ hl,mem_singleton] at heq
      exact hn (heq.symm ▸ hw)
    rw [ite_eq_right hw,ite_eq_right hn,(A.part z).2 _ _ h]

include hF in
lemma eligible_meas [Countable V] (R : V → V → Prop) (v : V) :
    Measurable fun z => A.eligible R z (sample e F z.2 v) := by
  have hr : readable (fun z : Draw G => sample e F z.2) :=
    fun w B => (sample_readable e hF w B).preimage measurable_snd
  exact (measurableSet_setOfPred.mp (hr v {K | 2 < meanCell (induced R) K})).and
    (Measurable.forall fun w => (readable_mem hr v w).imp (A.meas w))

include hF in
lemma take_read [Countable V] (R : V → V → Prop) : readable (A.takeCell R F) := by
  intro v B
  have h : (fun z => A.takeCell R F z v ∈ B) =
      fun z => if A.eligible R z (sample e F z.2 v) then sample e F z.2 v ∈ B
        else A.cell z v ∈ B := by
    funext z
    simp only [takeCell]
    split <;> rfl
  apply measurableSet_setOfPred.mpr
  rw [h]
  exact Measurable.ite (measurableSet_setOfPred.mpr (A.eligible_meas hF _ v))
    (measurableSet_setOfPred.mp ((sample_readable e hF v B).preimage measurable_snd))
    (measurableSet_setOfPred.mp (A.read v B))

/-- Use cells of the second sample contained entirely in the unassigned set
whenever their mean degree exceeds the available credit. -/
def patch [Countable V] (A : State e) (he : cayley R e S) {F : Finset V}
    (hF : F.Nonempty) : State e where
  cell := A.takeCell R F
  late z v := A.late z v ∧ ¬ A.eligible R z (sample e F z.2 v)
  part := A.take_part hF R
  read := A.take_read hF R
  meas v := (A.meas v).and (A.eligible_meas hF R v).not
  cell_move g z v := by
    have h : sample e F (relabel g z).2 (move e g v) =
        (sample e F z.2 v).map (move e g).toEmbedding := sample_equiv e hF g z.2 v
    simp only [takeCell,h,A.eligible_move he,A.cell_move]
    split <;> rfl
  late_move g z v := by
    have h : sample e F (relabel g z).2 (move e g v) =
        (sample e F z.2 v).map (move e g).toEmbedding := sample_equiv e hF g z.2 v
    simp only [h,A.eligible_move he,A.late_move]
  single z v h := by rw [takeCell,ite_eq_right h.2,A.single _ _ h.1]

variable [Countable V]

lemma patch_diff (z : Draw G) :
    (A.patch he hF).credit R z - A.credit R z =
      if A.eligible R z (sample e F z.2 (e 1)) then meanCell (induced R) (sample e F z.2 (e 1)) - 2
      else 0 := by
  by_cases h : A.eligible R z (sample e F z.2 (e 1))
  · have hl := h.2 _ ((sample_cells e hF z.2).1 _)
    simp [credit,weight,patch,takeCell,h,hl,A.single _ _ hl,mean_single he]
  · simp [credit,weight,patch,takeCell,h]

lemma patch_nonneg (z : Draw G) :
    0 ≤ (A.patch he hF).credit R z - A.credit R z := by
  rw [A.patch_diff he hF]
  split
  · rename_i h
    exact sub_nonneg.mpr h.1.le
  · exact le_rfl

lemma patch_surplus (z : Draw G) (hz : ∀ v ∈ sample e F z.2 (e 1), A.late z v) :
    (A.patch he hF).credit R z - A.credit R z = surplus R (sample e F z.2 (e 1)) := by
  rw [A.patch_diff he hF]
  by_cases h : 2 < meanCell (induced R) (sample e F z.2 (e 1))
  · rw [ite_eq_left (show A.eligible R z _ from ⟨h,hz⟩),surplus,max_eq_right (sub_nonneg.mpr h.le)]
  · rw [ite_eq_right (show ¬ A.eligible R z _ from fun h' => h h'.1),surplus,
      max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

lemma patch_gain (E : Set (Draw G)) (hm : MeasurableSet E) (δ : ℝ)
    (h : ∀ z ∈ E, (A.patch he hF).credit R z - A.credit R z = δ) :
    A.value R + δ * (prob G).real E ≤ (A.patch he hF).value R := by
  have hi : Integrable (E.indicator (1 : Draw G → ℝ)) (prob G) :=
    (integrable_const _).indicator hm
  rw [A.value_mean he,(A.patch he hF).value_mean he,← integral_indicator_one hm,
    ← integral_const_mul,← integral_add (A.credit_int he) (hi.const_mul δ)]
  refine integral_mono ((A.credit_int he).add (hi.const_mul δ))
    ((A.patch he hF).credit_int he) fun z => ?_
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Pi.one_apply,mul_one]
    linarith only [h z hz]
  · rw [Set.indicator_of_notMem hz,mul_zero,add_zero]
    exact sub_nonneg.mp (A.patch_nonneg he hF z)

end State
end FiberBound.Growth
