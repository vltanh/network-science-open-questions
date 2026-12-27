module

public import SwitchEnds.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchEnds

variable {D V : Type} {I A : Type}

theorem iso_refl (o : D → V) (p : D → D) : Iso o p p :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

theorem iso_symm {o : D → V} {p q : D → D} (h : Iso o p q) : Iso o q p := by
  obtain ⟨f, g, u, e⟩ := h
  refine ⟨f.symm, g.symm, fun x => g.injective ?_, fun x => f.injective ?_⟩
  · rw [← u, f.apply_symm_apply, g.apply_symm_apply]
  · rw [← e, f.apply_symm_apply, f.apply_symm_apply]

theorem iso_trans {o : D → V} {p q r : D → D} (h : Iso o p q) (k : Iso o q r) :
    Iso o p r := by
  obtain ⟨f, g, u, e⟩ := h
  obtain ⟨f', g', u', e'⟩ := k
  refine ⟨f.trans f', g.trans g', ?_, ?_⟩
  · intro x
    simp only [Equiv.trans_apply, u', u]
  · intro x
    simp only [Equiv.trans_apply, e', e]

theorem commute_swap (f : Equiv.Perm D) (a b x : D) :
    Equiv.swap (f a) (f b) (f x) = f (Equiv.swap a b x) := by
  simp [Equiv.swap_apply_def, apply_ite f]

/-- An isomorphism transports each switch. See `lem:transport`. -/
theorem relabel_switch {o : D → V} {p q : D → D} (h : Iso o p q) (a b : D) :
    ∃ i j, Iso o (flipEnds p a b) (flipEnds q i j) := by
  obtain ⟨f, g, u, e⟩ := h
  refine ⟨f a, f b, f, g, u, ?_⟩
  intro x
  simp only [flipEnds, commute_swap, e]

theorem pairing_flip {p : D → D} (hp : Pairing p) (a b : D) : Pairing (flipEnds p a b) := by
  constructor
  · intro x
    simp only [flipEnds, Equiv.swap_apply_self, hp.1 (Equiv.swap a b x)]
  · intro x e
    exact hp.2 _ (Equiv.swap_apply_eq_iff.mp e)

theorem stable_flip {p q : D → D} (hp : Pairing p) (hq : Pairing q)
    {x y : D} (he : p y = q y) (ne : p x ≠ q x) :
    flipEnds p (p x) (q x) y = q y := by
  have xy : y ≠ x := fun h => ne (h ▸ he)
  have a : y ≠ p x := by
    intro h
    subst y
    rw [hp.1 x] at he
    exact ne (by simpa [hq.1 (p x)] using (congrArg q he).symm)
  have b : y ≠ q x := by
    intro h
    subst y
    rw [hq.1 x] at he
    exact ne (by simpa [hp.1 (q x)] using (congrArg p he).symm)
  have z : p y ≠ q x := by rw [he]; exact hq.1.injective.ne xy
  unfold flipEnds
  rw [Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne
    (hp.1.injective.ne xy) z, he]

/-- Re-pair any finite set of ends. See `thm:local`. -/
theorem local_reach (o : D → V) {p q : D → D}
    (hp : Pairing p) (hq : Pairing q) (loc : Local p q) : Reach o p q := by
  obtain ⟨s, same⟩ := loc
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have eq := funext (fun x => same x (by simp))
    rw [eq]
    exact .refl
  | @insert x s _ ih =>
    by_cases eq : p x = q x
    · apply ih hp
      intro y hy
      by_cases e : y = x
      · exact e.symm ▸ eq
      exact same y (by simp [e, hy])
    apply Relation.ReflTransGen.head (b := flipEnds p (p x) (q x)) (.inr ⟨_, _, rfl⟩)
    apply ih (pairing_flip hp _ _)
    intro y hy
    by_cases e : y = x
    · subst y
      unfold flipEnds
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hp.2 x)) (Ne.symm (hq.2 x)),
        Equiv.swap_apply_left]
    exact stable_flip hp hq (same y (by simp [e, hy])) eq

end SwitchEnds
