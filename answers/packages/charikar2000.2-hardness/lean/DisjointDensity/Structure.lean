module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

private theorem mate_ne (x : Point V) : mate x ≠ x := by
  intro h
  have g := congrArg (fun y : Point V => y.2.2.2) h
  cases e : x.2.2.2 <;> simp [mate, e] at g

theorem mate_mate (x : Point V) : mate (mate x) = x := by
  simp [mate]

private theorem across_across (x : Point V) : across (across x) = x := rfl

private theorem symm_active (H : Arc V) (h : Simple H) (x : Point V)
    (hx : active H x) : active H (across x) :=
  ⟨h.2 _ _ hx.1, hx.2⟩

private theorem symm_build (H : Arc V) (h : Simple H) (x y : Point V) :
    build H x y → build H y x := by
  rintro (⟨hne, ht⟩|⟨ha, rfl⟩)
  · left
    refine ⟨hne.symm, ?_⟩
    rintro ⟨hy, rfl⟩
    exact ht ⟨symm_active H h y hy, (across_across y).symm⟩
  · exact Or.inr ⟨ha, (mate_mate x).symm⟩

private def perm (H : Arc V) (x : Point V) : Equiv.Perm (Point V) :=
  if active H x then Equiv.swap (across x) (mate x) else Equiv.refl _

private theorem perm_ne (H : Arc V) (h : Simple H) (x y : Point V) :
    build H x y ↔ (perm H x y).1 ≠ x.1 := by
  by_cases ha : active H x
  · have hn : (across x).1 ≠ x.1 := by
      intro he
      exact h.1 _ (he ▸ show H x.1 (across x).1 from ha.1)
    have hd : across x ≠ mate x := fun hp => hn (show (across x).1 = (mate x).1 from congrArg Prod.fst hp)
    by_cases hy : y = across x
    · simp [hy, perm, ha, build, hd]
      rfl
    by_cases hm : y = mate x
    · simp [hm, perm, ha, build, hn]
    simp only [perm, ha, ite_true, Equiv.swap_apply_of_ne_of_ne hy hm]
    simp [build, hy, hm, ne_comm]
  · simp [build, perm, ha, ne_comm]

/-- The output is a regular simple symmetric graph. See `lem:regular`. -/
theorem regular (V : Type) [Fintype V] (H : Arc V) (h : Simple H) :
    Simple (build H) ∧ ∀ x, #(univ.filter (build H x)) = (Fintype.card V - 1) * width V := by
  constructor
  · refine ⟨fun x => ?_, symm_build H h⟩
    rintro (⟨he, _⟩|⟨_, he⟩)
    · exact he rfl
    · exact mate_ne x he.symm
  intro x
  let U := (univ.erase x.1) ×ˢ (univ : Finset (Copies V))
  have hc : #(univ.filter (build H x)) = #U := by
    apply card_bijective _ (perm H x).bijective
    intro y
    simp [U, perm_ne H h]
  rw [hc]
  simp [U, width]

end DisjointDensity
