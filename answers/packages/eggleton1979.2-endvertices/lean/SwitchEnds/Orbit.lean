module

public import SwitchEnds.Pairings

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchEnds

variable {D V : Type} {I A : Type}

theorem small_flip {p q : D → D} (loc : Local p q)
    (h : Pairing q) (a b : D) : Local p (flipEnds q a b) := by
  obtain ⟨s, same⟩ := loc
  refine ⟨insert a (insert b (insert (q a) (insert (q b) s))), ?_⟩
  intro x out
  simp only [mem_insert, not_or] at out
  obtain ⟨xa, xb, qa, qb, xs⟩ := out
  have ha : q x ≠ a := fun he => qa (by rw [← he, h.1 x])
  have hb : q x ≠ b := fun he => qb (by rw [← he, h.1 x])
  rw [same x xs, flipEnds, Equiv.swap_apply_of_ne_of_ne xa xb,
    Equiv.swap_apply_of_ne_of_ne ha hb]

/-- A finite perturbation up to isomorphism describes the whole component. See `thm:orbit`. -/
theorem orbit (o : D → V) {p q : D → D} (hp : Pairing p) :
    Reach o p q ↔ ∃ r, Pairing r ∧ Local p r ∧ Iso o r q := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨p, hp, ⟨∅, fun _ _ => rfl⟩, iso_refl _ _⟩
    | tail _ step ih =>
      obtain ⟨r, ok, loc, iso⟩ := ih
      rcases step with eq | ⟨x, y, rfl⟩
      · exact ⟨r, ok, loc, iso_trans iso eq⟩
      · obtain ⟨a, b, c⟩ := relabel_switch (iso_symm iso) x y
        exact ⟨_, pairing_flip ok a b, small_flip loc ok a b, iso_symm c⟩
  · rintro ⟨r, hg, l, e⟩
    exact Relation.ReflTransGen.tail (local_reach o hp hg l) (.inl e)

theorem endpoint_iso {o : D → V} {p q : D → D} (e : Iso o p q) (h : Endvertex o p) :
    Endvertex o q := by
  obtain ⟨a, b, diff, typ⟩ := h
  obtain ⟨i, j, f⟩ := relabel_switch e a b
  refine ⟨i, j, fun v => diff (iso_trans e (iso_trans v (iso_symm f))), ?_⟩
  intro k l
  obtain ⟨x, y, g⟩ := relabel_switch (iso_symm e) k l
  rcases typ x y with z | z
  · exact .inl (iso_trans (iso_symm e) (iso_trans z (iso_symm g)))
  · exact .inr (iso_trans (iso_symm f) (iso_trans z (iso_symm g)))

/-- A component test using one finite re-pairing. See `thm:endpoint`. -/
theorem endpoint (o : D → V) {p : D → D} (hp : Pairing p) :
    (∃ q, Reach o p q ∧ Endvertex o q) ↔
      ∃ r, Pairing r ∧ Local p r ∧ Endvertex o r := by
  constructor
  · rintro ⟨q, w, h⟩
    obtain ⟨r, hr, loc, e⟩ := (orbit o hp).mp w
    exact ⟨r, hr, loc, endpoint_iso (iso_symm e) h⟩
  · rintro ⟨r, h, loc, leaf⟩
    exact ⟨r, (orbit o hp).mpr ⟨r, h, loc, iso_refl _ _⟩, leaf⟩

end SwitchEnds
