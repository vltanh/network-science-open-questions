module

public import CliqueSubdivisions.ShortAdvanceCount

@[expose] public section

namespace CliqueSubdivisions.Short.Advance

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms (rest child fibre mem_fibre rest_iff child_iff)

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U S X : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {D T d h : ℕ} {a : α} {i j : I}

lemma collide (hr : Ready D T f root P H R U L F) (hi : i ∈ F a)
    (hj : j ∈ R.erase i) (hu : j ∉ U) :
    Ready D T f root P (child P H i j) (rest R i j) U L (fun b => rest (F b) i j) := by
  have hiU := disjoint_left.mp (hr.apart a) hi
  refine ⟨hr.law.child_law (hr.live a hi) hj,
    subset_erase.mpr ⟨subset_erase.mpr ⟨hr.sub,hiU⟩,hu⟩,hr.full,hr.many,hr.few,
    hr.blank,hr.fresh,hr.clear,?_,?_,?_,?_⟩
  · exact fun b => rest_mono (hr.live b) _ _
  · exact fun b => Disjoint.mono_left (rest_sub _ _ _) (hr.apart b)
  · exact fun b c hbc => Disjoint.mono (rest_sub _ _ _) (rest_sub _ _ _) (hr.distinct b c hbc)
  exact fun ω hω b k hk => hr.reached _ (child_iff.mp hω).1 _ k (rest_sub _ _ _ hk)

lemma extend_label (hr : Ready D T f root P H R U L F) (hu : j ∈ U)
    (a : α) (v : V) (b : α) (he : L v = some b) :
    Function.update L (f j) (some a) v = some b := by
  have hv : v ≠ f j := by
    rintro rfl
    rw [hr.blank _ hu] at he
    contradiction
  rw [Function.update_of_ne hv,he]

variable [DecidableEq α]

/-- Only the active arm gains children. -/
def addSlots (F : α → Finset I) (a : α) (i : I) (X : Finset I) :=
  Function.update F a ((F a).erase i ∪ X)

omit [Fintype I] in
lemma active (F : α → Finset I) (a : α) (i : I) (X : Finset I) :
    addSlots F a i X a = (F a).erase i ∪ X := by rw [addSlots,Function.update_self]

omit [Fintype I] in
lemma inactive {b : α} (hb : b ≠ a) : addSlots F a i X b = F b :=
  Function.update_of_ne hb _ _

omit [Fintype I] in
lemma active_card (hi : i ∈ F a) (hx : Disjoint (F a) X) :
    (addSlots F a i X a).card = (F a).card - 1 + X.card := by
  rw [active,card_union_of_disjoint (Disjoint.mono_left (erase_subset _ _) hx),
    card_erase_of_mem hi]

omit [Fintype I] in
lemma add_total [Fintype α] (hi : i ∈ F a) (hx : Disjoint (F a) X) :
    (∑ b, (addSlots F a i X b).card) + 1 = (∑ b, (F b).card) + X.card := by
  have he : (∑ b ∈ univ.erase a, (addSlots F a i X b).card) =
      ∑ b ∈ univ.erase a, (F b).card :=
    sum_congr rfl fun _ hb => congrArg card (inactive (mem_erase.mp hb).1)
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add univ (fun b => (F b).card) (mem_univ a),
    he,active_card hi hx]
  have := card_pos.mpr ⟨i,hi⟩
  omega

lemma add_layer (hr : Ready D T f root P H R U L F) (hu : j ∈ U)
    (hx : X ⊆ (fibre f (f j)).erase j) (hs : S ⊆ F a) (hi : i ∈ S)
    (hc : (F a).card = S.card + h)
    (h₀ : ∀ ω ∈ H, ∀ i ∈ S, Trace f root (P ω) L a d i)
    (h₁ : ∀ ω ∈ H, ∀ i ∈ F a, Trace f root (P ω) L a (d+1) i) :
    Layer f root P (child P H i j) (Function.update L (f j) (some a))
      (addSlots F a i X) a d (h+X.card) := by
  have hd := Disjoint.mono_right (hx.trans ((erase_subset _ _).trans (hr.full _ hu))) (hr.apart a)
  have hl := extend_label hr hu a
  refine ⟨S.erase i,?_,?_,?_,?_⟩
  · rw [active]
    exact (erase_subset_erase i hs).trans subset_union_left
  · rw [active_card (hs hi) hd,card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · exact fun _ hw _ ht => (h₀ _ (child_iff.mp hw).1 _ (mem_erase.mp ht).2).extend hl
  intro ω hω t ht
  obtain ⟨hω,he⟩ := child_iff.mp hω
  rw [active] at ht
  rcases mem_union.mp ht with ht|ht
  · exact (h₁ _ hω _ (mem_erase.mp ht).2).extend hl
  refine Trace.next ((h₀ _ hω _ hi).extend hl) ?_ ?_
  · rw [he,Function.update_self]
  rw [he]
  exact mem_fibre.mp (mem_erase.mp (hx ht)).2

end

end CliqueSubdivisions.Short.Advance
