module

public import FiberBound.GrowthState

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth.State

open MeasureTheory

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

variable (A : State e) (he : cayley R e S) (s : G)

def joins (z : Draw G) (v : V) : Prop := A.late z v ∧ ¬ A.late z (nextVertex e s v)

def mark (z : Draw G) (v : V) : ℝ := if A.joins s z v then 0 else 1

lemma mark_meas : Measurable (A.mark s) := by
  refine Measurable.of_eval fun v => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOfPred.mpr ((A.meas v).and (A.meas _).not)

lemma mark_move (g : G) (z : Draw G) :
    A.mark s (relabel g z) = actOnLabels (move e g) (A.mark s z) := by
  funext v
  obtain ⟨w,rfl⟩ := (move e g).surjective v
  have hj : A.joins s (relabel g z) (move e g w) ↔ A.joins s z w := by
    simp only [joins,next_comm,A.late_move]
  simp only [apply_label,mark,hj]

include he in
lemma label (z : Draw G) (v : V) :
    labelCell R (nextVertex e s) (A.cell z) (A.mark s z) v =
      if A.joins s z v then A.cell z (nextVertex e s v) else A.cell z v := by
  by_cases h : A.joins s z v
  · have h0 : induced R (A.cell z v) v = 0 := by
      rw [A.single _ _ h.1]
      obtain ⟨x,rfl⟩ := e.surjective v
      simp [induced,he.2.2.2,he.1]
    norm_num [labelCell,mark,h,h0]
  · norm_num [labelCell,mark,h]

lemma no_link (z : Draw G) (v w : V) (hv : A.late z v) (hw : ¬ A.late z w) :
    v ∉ A.cell z w := by
  intro h
  have h' := ((A.part z).mem_iff w v).mp h
  rw [A.single _ _ hv,mem_singleton] at h'
  exact hw (h'.symm ▸ hv)

include he in
lemma still_single (z : Draw G) (v : V) (hv : A.late z v) (ht : A.late z (nextVertex e s v)) :
    regroup R (nextVertex e s) (A.cell z) (A.mark s z) v = {v} := by
  have hn : ¬ A.joins s z v := fun h => h.2 ht
  ext w
  rw [(A.part z).mem_regroup,A.label he,A.label he,ite_eq_right hn,A.single _ _ hv,mem_singleton]
  constructor
  · intro h
    split at h
    · rename_i hw
      exact (A.no_link z v _ hv hw.2 (by simp [h])).elim
    · have hw := (A.part z).1 w
      simpa [h] using hw
  · rintro rfl
    rw [ite_eq_right hn,A.single _ _ hv]

/-- Move each unassigned vertex with an assigned s-neighbor into that neighbor's cell. -/
def step [Countable V] (A : State e) (he : cayley R e S) (s : G) : State e where
  cell z := regroup R (nextVertex e s) (A.cell z) (A.mark s z)
  late z v := A.late z v ∧ A.late z (nextVertex e s v)
  part z := (A.part z).regroup
  read v B := (regroup_readable A.part A.read R (nextVertex e s) v B).preimage
    (measurable_id.prodMk (A.mark_meas s))
  meas v := (A.meas v).and (A.meas _)
  cell_move g z v := by
    rw [A.mark_move]
    exact regroup_map _ (he.move_iff g) (next_comm e s g) (A.part z) (A.part _)
      (A.cell_move g z) v
  late_move g z v := by simp only [next_comm,A.late_move]
  single z v h := A.still_single he s z v h.1 h.2

variable [Countable V]

lemma step_subset (z : Draw G) (v : V) : A.cell z v ⊆ (A.step he s).cell z v := by
  intro w hw
  by_cases h : A.late z v
  · rw [A.single _ _ h,mem_singleton] at hw
    exact hw.symm ▸ ((A.step he s).part z).1 v
  have hw' : ¬ A.late z w := fun h' => A.no_link z _ _ h' h hw
  apply ((A.part z).mem_regroup _ _).mpr
  rw [A.label he,A.label he,ite_eq_right (show ¬A.joins s z w from fun a => hw' a.1),
    ite_eq_right (show ¬A.joins s z v from fun a => h a.1),(A.part z).2 _ _ hw]

lemma new_link (z : Draw G) (v : V) (h : A.joins s z v) :
    nextVertex e s v ∈ (A.step he s).cell z v ∧ nextVertex e s v ∉ A.cell z v := by
  constructor
  · apply ((A.part z).mem_regroup _ _).mpr
    rw [A.label he,A.label he,ite_eq_left h,ite_eq_right
      (show ¬ A.joins s z (nextVertex e s v) from fun a => h.2 a.1)]
  · exact mt ((A.part z).mem_iff _ _).mp (A.no_link _ _ _ h.1 h.2)

lemma degree_gain (z : Draw G) (w : V) (hw : R (e 1) w) (h : w ∉ A.cell z (e 1))
    (h' : w ∈ (A.step he s).cell z (e 1)) :
    A.degree R z + 1 ≤ (A.step he s).degree R z := by
  have hp : (A.cell z (e 1)).filter (R (e 1)) ⊂ ((A.step he s).cell z (e 1)).filter (R (e 1)) :=
    ⟨filter_subset_filter _ (A.step_subset he s z _),
      fun ht => h (mem_filter.mp (ht (mem_filter.mpr ⟨h',hw⟩))).1⟩
  unfold degree induced
  exact_mod_cast Nat.succ_le_of_lt (card_lt_card hp)

lemma lost (z : Draw G) (v : V) :
    A.weight z v - (A.step he s).weight z v = if A.joins s z v then 1 else 0 := by
  by_cases hv : A.late z v
  · by_cases ht : A.late z (nextVertex e s v) <;> simp [step,weight,joins,hv,ht]
  · simp [step,weight,joins,hv]

/-- A newly assigned vertex earns one incidence at each end of its new edge. -/
lemma local_gain (hs : s ∈ S) (z : Draw G) :
    A.degree R z + (A.weight z (e 1) - (A.step he s).weight z (e 1)) +
      (A.weight z (e s⁻¹) - (A.step he s).weight z (e s⁻¹)) ≤ (A.step he s).degree R z := by
  have ht : nextVertex e s (e s⁻¹) = e 1 := by simp [nextVertex]
  rw [A.lost,A.lost]
  by_cases h : A.joins s z (e 1)
  · have hi : ¬ A.joins s z (e s⁻¹) := fun h' => h'.2 (ht.symm ▸ h.1)
    rw [ite_eq_left h,ite_eq_right hi,add_zero]
    have ha : R (e 1) (nextVertex e s (e 1)) := by simp [nextVertex,he.2.2.2,hs]
    exact A.degree_gain he s z _ ha (A.new_link he s z _ h).2 (A.new_link he s z _ h).1
  rw [ite_eq_right h,add_zero]
  by_cases hi : A.joins s z (e s⁻¹)
  · rw [ite_eq_left hi]
    have ha : R (e 1) (e s⁻¹) := (he.2.2.2 _ _).mpr (by simpa using he.2.1 s hs)
    have hm := A.new_link he s z _ hi
    rw [ht] at hm
    exact A.degree_gain he s z _ ha (mt ((A.part z).mem_iff _ _).mp hm.2)
      ((((A.step he s).part z).mem_iff _ _).mp hm.1)
  rw [ite_eq_right hi,add_zero]
  exact regroup_mono he (A.part z) _

lemma step_le (hs : s ∈ S) : A.value R ≤ (A.step he s).value R := by
  let B := A.step he s
  have hi (v : V) := (A.weight_int v).sub (B.weight_int v)
  have h := integral_mono (((A.degree_int he).add (hi (e 1))).add (hi (e s⁻¹)))
    (B.degree_int he) (A.local_gain he s hs)
  rw [integral_add' ((A.degree_int he).add (hi (e 1))) (hi (e s⁻¹)),
    integral_add' (A.degree_int he) (hi (e 1)),
    integral_sub' (A.weight_int _) (B.weight_int _),integral_sub' (A.weight_int _) (B.weight_int _),
    A.weight_mean,B.weight_mean,A.weight_mean,B.weight_mean] at h
  change A.score R + (A.mass - B.mass) + (A.mass - B.mass) ≤ B.score R at h
  change A.score R + 2*A.mass ≤ B.score R + 2*B.mass
  linarith

end FiberBound.Growth.State
