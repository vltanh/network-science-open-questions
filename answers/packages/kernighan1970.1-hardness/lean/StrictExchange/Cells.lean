module

public import StrictExchange.Rounding

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

abbrev Cell (X P : Type) := X × Slot P × Slot P

def face (v : Fiber X P) : Cell X P := (v.1,v.2.1,v.2.2.1)
def layer (v : Fiber X P) : Bool := v.2.2.2
def tile (a : Cell X P) (b : Bool) : Fiber X P := (a.1,a.2.1,a.2.2,b)
def atPort (a : X × P) : Cell X P := (a.1,jack a.2)

@[simp] theorem face_tile (a : Cell X P) (b : Bool) : face (tile a b) = a := rfl
@[simp] theorem layer_tile (a : Cell X P) (b : Bool) : layer (tile a b) = b := rfl
@[simp] theorem tile_face (v : Fiber X P) : tile (face v) (layer v) = v := rfl
theorem atPort_inj : Function.Injective (atPort (X := X) (P := P)) := by
  intro a b eq
  exact Prod.ext (congrArg (fun t : Cell X P => t.1) eq) (jack_inj (congrArg Prod.snd eq))

def redirect (π : Equiv.Perm (X × P)) (a : Cell X P) : Cell X P :=
  if hit : ∃ z, atPort z = a then atPort (π hit.choose) else a

theorem redirect_at (π : Equiv.Perm (X × P)) (z : X × P) :
    redirect π (atPort z) = atPort (π z) := by
  have hit : ∃ t, atPort t = atPort z := ⟨z,rfl⟩
  rw [redirect, dite_eq_left hit, atPort_inj hit.choose_spec]

theorem redirect_other (π : Equiv.Perm (X × P)) {a : Cell X P}
    (out : ¬terminal a.2.1 a.2.2) : redirect π a = a := by
  rw [redirect, dite_eq_right]
  rintro ⟨t,rfl⟩
  exact out ⟨t.2,rfl⟩

theorem cell_cases (a : Cell X P) : (¬terminal a.2.1 a.2.2) ∨ ∃ t, atPort t = a := by
  by_cases e : terminal a.2.1 a.2.2
  · obtain ⟨p,eq⟩ := e
    exact .inr ⟨(a.1,p), Prod.ext rfl eq⟩
  · exact .inl e

def wiring (π : Equiv.Perm (X × P)) : Equiv.Perm (Cell X P) where
  toFun := redirect π
  invFun := redirect π.symm
  left_inv a := by
    rcases cell_cases a with out|⟨t,rfl⟩
    · rw [redirect_other _ out, redirect_other _ out]
    · rw [redirect_at, redirect_at, Equiv.symm_apply_apply]
  right_inv a := by
    rcases cell_cases a with out|⟨t,rfl⟩
    · rw [redirect_other _ out, redirect_other _ out]
    · rw [redirect_at, redirect_at, Equiv.apply_symm_apply]

/-- Crossing to the other layer follows the contact permutation at
    ports and the unchanged rung elsewhere. -/
def twin (π : Equiv.Perm (X × P)) (v : Fiber X P) : Fiber X P :=
  if layer v then tile ((wiring π).symm (face v)) false else tile (wiring π (face v)) true

@[simp] theorem twin_h (π : Equiv.Perm (X × P)) (a : Cell X P) :
    twin π (tile a false) = tile (wiring π a) true := rfl

@[simp] theorem twin_v (π : Equiv.Perm (X × P)) (a : Cell X P) :
    twin π (tile a true) = tile ((wiring π).symm a) false := rfl

@[simp] theorem twin_twice (π : Equiv.Perm (X × P)) (v : Fiber X P) :
    twin π (twin π v) = v := by
  rw [← tile_face v]
  cases layer v <;> simp

theorem twin_other_layer (π : Equiv.Perm (X × P)) (v : Fiber X P) :
    layer (twin π v) ≠ layer v := by
  rw [← tile_face v]
  cases layer v <;> simp

end StrictExchange
end
