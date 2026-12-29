module

public import DyadScores.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScores

variable {V : Type}

private theorem extend {H E : V → V → Prop} (he : Equivalence E)
    (hh : ∀ x y, H x y → E x y) {x y : V} (h : Relation.EqvGen H x y) : E x y := by
  induction h with
  | rel x y h => exact hh x y h
  | refl x => exact he.refl x
  | symm _ _ _ ih => exact he.symm ih
  | trans _ _ _ _ _ u v => exact he.trans u v

/-- The equivalence closure is admissible exactly when any partition is. See `thm:closure`. -/
theorem feasible {V : Type} (H L : V → V → Prop) :
    (∃ E, Legal H L E) ↔ Legal H L (Relation.EqvGen H) := by
  constructor
  · rintro ⟨E,he,hh,hl⟩
    exact ⟨Relation.EqvGen.equivalence H,Relation.EqvGen.rel,
      fun x y hxy h => hl _ _ hxy (extend he hh h)⟩
  exact fun h => ⟨_,h⟩

/-- The closure consists precisely of pairs that must be together. See `lem:forced`. -/
theorem forced {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → E i j) ↔ Relation.EqvGen H i j := by
  constructor
  · exact fun hf => hf _ ((feasible H L).mp h)
  exact fun hc _ he => extend he.1 he.2.1 hc

/-- Two actors must be separate precisely when their components conflict. See `thm:apart`. -/
theorem split {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → ¬ E i j) ↔ Apart H L i j := by
  let C := Relation.EqvGen H
  have hC := (feasible H L).mp h
  have he : Equivalence C := hC.1
  constructor
  · intro hs
    by_contra hn
    let G := fun x => C x i ∨ C x j
    let E := fun x y => C x y ∨ (G x ∧ G y)
    have transport {x y} (hxy : C x y) : G y → G x :=
      fun hy => Or.imp (he.trans hxy) (he.trans hxy) hy
    have eqE : Equivalence E := by
      refine ⟨fun x => Or.inl (he.refl x),?_,?_⟩
      · rintro x y (hxy|⟨hx,hy⟩)
        · exact Or.inl (he.symm hxy)
        exact Or.inr ⟨hy,hx⟩
      rintro x y z (hxy|⟨hx,hy⟩) (hyz|⟨hy',hz⟩)
      · exact Or.inl (he.trans hxy hyz)
      · exact Or.inr ⟨transport hxy hy',hz⟩
      · exact Or.inr ⟨hx,transport (he.symm hyz) hy⟩
      exact Or.inr ⟨hx,hz⟩
    have ok : Legal H L E := by
      refine ⟨eqE,fun x y hxy => Or.inl (hC.2.1 x y hxy),?_⟩
      rintro x y hl (hxy|⟨(hx|hx),(hy|hy)⟩)
      · exact hC.2.2 x y hl hxy
      · exact hC.2.2 x y hl (he.trans hx (he.symm hy))
      · exact hn ⟨x,y,hl,Or.inl ⟨hx,hy⟩⟩
      · exact hn ⟨x,y,hl,Or.inr ⟨hx,hy⟩⟩
      exact hC.2.2 x y hl (he.trans hx (he.symm hy))
    exact hs E ok (Or.inr ⟨Or.inl (he.refl i),Or.inr (he.refl j)⟩)
  rintro ⟨x,y,hl,hxy⟩ E ⟨he',hh,hl'⟩ hij
  apply hl' x y hl
  rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact he'.trans (he'.trans (extend he' hh hx) hij) (he'.symm (extend he' hh hy))
  exact he'.trans (he'.trans (extend he' hh hx) (he'.symm hij)) (he'.symm (extend he' hh hy))

end DyadScores
