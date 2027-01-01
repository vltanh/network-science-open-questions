module

public import CliqueSubdivisions.ShortAdvanceLayer

@[expose] public section

namespace CliqueSubdivisions.Short.Advance

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms (rest child fibre mem_fibre rest_iff child_iff)

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U X : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {D T d h : ℕ} {a : α} {i j : I}
  [DecidableEq α]

lemma add_ready (hr : Ready D T f root P H R U L F) (hi : i ∈ F a)
    (hj : j ∈ R.erase i) (hu : j ∈ U) (hx : X ⊆ (fibre f (f j)).erase j)
    (hd : d < T) (hl : Layer f root P (child P H i j) (Function.update L (f j) (some a))
      (addSlots F a i X) a d h) :
    Ready D T f root P (child P H i j) (rest R i j) (U \ fibre f (f j))
      (Function.update L (f j) (some a)) (addSlots F a i X) := by
  have hiU := disjoint_left.mp (hr.apart a) hi
  have hsub := hr.full j hu
  have hfree (b) : j ∉ F b := fun he => disjoint_left.mp (hr.apart b) he hu
  have hxU : X ⊆ U := hx.trans ((erase_subset _ _).trans hsub)
  have hxF (b) : Disjoint (F b) X := Disjoint.mono_right hxU (hr.apart b)
  refine ⟨hr.law.child_law (hr.live _ hi) hj,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hm
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hm
    exact rest_iff.mpr ⟨fun h => hne (mem_fibre.mpr (congrArg f h)),
      fun h => hiU (h ▸ hu),hr.sub hu⟩
  · intro x hm y he
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨hr.full _ hu he,fun hy =>
      hne (mem_fibre.mpr ((mem_fibre.mp he).symm.trans (mem_fibre.mp hy)))⟩
  · exact fun _ h => hr.many _ (mem_sdiff.mp h).1
  · exact fun _ h => hr.few _ (mem_sdiff.mp h).1
  · intro x hm
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hm
    rw [Function.update_of_ne (mt mem_fibre.mpr hne),hr.blank _ hu]
  · exact fun _ h => hr.fresh _ (mem_sdiff.mp h).1
  · intro b
    rw [Function.update_of_ne (hr.fresh _ hu b).symm,hr.clear]
  · intro b x hm
    by_cases hb : b = a
    · subst b
      rw [active] at hm
      rcases mem_union.mp hm with hm|hm
      · obtain ⟨hne,hm⟩ := mem_erase.mp hm
        exact rest_iff.mpr ⟨fun h => hfree a (h ▸ hm),hne,hr.live a hm⟩
      exact rest_iff.mpr ⟨(mem_erase.mp (hx hm)).1,fun h => hiU (h ▸ hxU hm),hr.sub (hxU hm)⟩
    rw [inactive hb] at hm
    exact rest_iff.mpr ⟨fun h => hfree b (h ▸ hm),fun h =>
      disjoint_left.mp (hr.distinct b a hb) hm (h.symm ▸ hi),hr.live b hm⟩
  · intro b
    by_cases hb : b = a
    · subst b
      rw [active,disjoint_union_left]
      refine ⟨Disjoint.mono (erase_subset _ _) sdiff_subset (hr.apart a),?_⟩
      exact disjoint_left.mpr fun _ hx' hm => (mem_sdiff.mp hm).2 (mem_erase.mp (hx hx')).2
    rw [inactive hb]
    exact Disjoint.mono_right sdiff_subset (hr.apart b)
  · intro b c hbc
    by_cases hb : b = a
    · subst b
      rw [active,inactive hbc.symm,disjoint_union_left]
      exact ⟨Disjoint.mono_left (erase_subset _ _) (hr.distinct _ _ hbc),(hxF c).symm⟩
    by_cases hc : c = a
    · subst c
      rw [inactive hb,active,disjoint_union_right]
      exact ⟨Disjoint.mono_right (erase_subset _ _) (hr.distinct _ _ hbc),hxF b⟩
    rw [inactive hb,inactive hc]
    exact hr.distinct _ _ hbc
  intro ω hω b x hm
  by_cases hb : b = a
  · subst b
    obtain ⟨_,_,_,_,ht⟩ := hl
    exact (ht ω hω x hm).mono hd
  rw [inactive hb] at hm
  exact (hr.reached _ (child_iff.mp hω).1 b x hm).extend (extend_label hr hu a)

end

end CliqueSubdivisions.Short.Advance
