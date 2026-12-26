module

public import CriticalExit.Coins

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {V I : Type*} {g : I → Bond V} {s o o' : Finset I} {B C T Y : Finset V}
    {x v : V}

lemma Wet.mono (w : Wet g o B x v) (ho : o ⊆ o') (hB : B ⊆ T) :
    Wet g o' T x v := by
  induction w with
  | start => exact .start
  | step _ hu hi ha ih => exact .step ih (hB hu) (ho hi) ha

lemma Wet.in_core (w : Wet g o B x v) : Wet g o (core g o B x) x v := by
  induction w with
  | start => exact .start
  | step h hu hi ha ih => exact .step ih (mem_filter.mpr ⟨hu,h⟩) hi ha

lemma not_internal {e : Bond V} {u : V} (h : crosses e C T) (hu : u ∈ C)
    (hv : v ∈ C) : ¬ e.allows u v := by
  obtain ⟨a, _, b, _, hb, ha⟩ := h
  rintro (hs | hs) <;> rcases ha with ha | ha
  · exact hb ((show b = v by exact ha.2.symm.trans hs.2).symm ▸ hv)
  · exact hb ((show b = u by exact ha.2.1.symm.trans hs.1).symm ▸ hu)
  · exact hb ((show b = u by exact ha.2.symm.trans hs.2.2).symm ▸ hu)
  · exact hb ((show b = v by exact ha.2.1.symm.trans hs.2.1).symm ▸ hv)

lemma spans_inert {i : I} (hi : i ∈ cut g s C T) :
    spans g C x (insert i o) ↔ spans g C x o := by
  refine ⟨fun h => ⟨h.1, fun v hv => ?_⟩, fun h => ⟨h.1, fun v hv =>
    (h.2 v hv).mono (subset_insert _ _) (Subset.refl _)⟩⟩
  have hw := h.2 v hv
  induction hw with
  | start => exact .start
  | @step u v j _ hu hj ha ih =>
    rcases mem_insert.mp hj with rfl | hjo
    · exact False.elim (not_internal (mem_filter.mp hi).2 hu hv ha)
    · exact .step (ih hu) hu hjo ha

/-- A reached set is determined by its internal reachability and the closed cut.
An undirected bond can occur in either orientation. -/
theorem core_iff (hx : x ∈ T) (hc : C ⊆ T) (ho : o ⊆ s) :
    core g o T x = C ↔ spans g C x o ∧ Disjoint o (cut g s C T) := by
  constructor
  · rintro rfl
    refine ⟨⟨mem_filter.mpr ⟨hx,.start⟩, fun y hy =>
      Wet.in_core (mem_filter.mp hy).2⟩, disjoint_left.mpr ?_⟩
    intro i hi hit
    obtain ⟨u, hu, v, hv, nv, ha⟩ := (mem_filter.mp hit).2
    obtain ⟨hut, hw⟩ := mem_filter.mp hu
    exact nv (mem_filter.mpr ⟨hv, Wet.step hw hut hi ha⟩)
  · rintro ⟨hs, hd⟩
    refine Subset.antisymm ?_ (fun v hv => mem_filter.mpr
      ⟨hc hv, (hs.2 v hv).mono (Subset.refl _) hc⟩)
    intro v hv
    obtain ⟨hvt, hw⟩ := mem_filter.mp hv
    clear hv
    induction hw with
    | start => exact hs.1
    | @step u v i _ hu hi ha ih =>
      by_contra hn
      exact disjoint_left.mp hd hi (mem_filter.mpr ⟨ho hi, u, ih hu, v, hvt, hn, ha⟩)

theorem miss_iff (h : Disjoint B Y) :
    (∀ y ∈ Y, ¬ Wet g o B x y) ↔ core g o (B ∪ Y) x ⊆ B := by
  constructor
  · intro hn v hv
    have restrict : ∀ w, Wet g o (B ∪ Y) x w → Wet g o B x w := by
      intro w hw
      induction hw with
      | start => exact .start
      | @step u w i _ hu hi ha ih =>
        rcases mem_union.mp hu with h | h
        · exact .step ih h hi ha
        · exact False.elim (hn u h ih)
    obtain ⟨hv', hw⟩ := mem_filter.mp hv
    exact (mem_union.mp hv').resolve_right (fun hy => hn v hy (restrict v hw))
  · intro hs y hy hw
    exact disjoint_left.mp h (hs (mem_filter.mpr
      ⟨mem_union_right B hy, hw.mono (Subset.refl _) subset_union_left⟩)) hy

end CriticalExit
