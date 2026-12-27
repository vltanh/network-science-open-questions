module

public import StrictExchange.Cells

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

def step (σ : Equiv.Perm (Slot P)) : Fiber X P → Fiber X P
  | (u,i,j,false) => (u,i,σ j,false)
  | (u,i,j,true) => (u,σ i,j,true)

variable [Fintype P]

def roll (X P : Type) [Fintype P] : Equiv.Perm (Fiber X P) where
  toFun := step (shift P)
  invFun := step (shift P).symm
  left_inv := by rintro ⟨u,i,j,b⟩; cases b <;> simp [step]
  right_inv := by rintro ⟨u,i,j,b⟩; cases b <;> simp [step]

@[simp] theorem roll_h (u : X) (i j : Slot P) :
    roll X P (u,i,j,false) = (u,i,shift P j,false) := rfl

@[simp] theorem roll_v (u : X) (i j : Slot P) :
    roll X P (u,i,j,true) = (u,shift P i,j,true) := rfl

@[simp] theorem roll_layer (v : Fiber X P) : layer (roll X P v) = layer v := by
  rcases v with ⟨u,i,j,b⟩
  cases b <;> rfl

@[simp] theorem roll_group (v : Fiber X P) : (roll X P v).1 = v.1 := by
  rcases v with ⟨u,i,j,b⟩
  cases b <;> rfl

@[simp] theorem inverse_layer (v : Fiber X P) : layer ((roll X P).symm v) = layer v := by
  rw [← roll_layer ((roll X P).symm v), Equiv.apply_symm_apply]

@[simp] theorem inverse_group (v : Fiber X P) : ((roll X P).symm v).1 = v.1 := by
  rw [← roll_group ((roll X P).symm v), Equiv.apply_symm_apply]

theorem roll_ne (v : Fiber X P) : roll X P v ≠ v := by
  rcases v with ⟨u,i,j,b⟩
  cases b <;> simp [shift_ne]

theorem inverse_ne (v : Fiber X P) : (roll X P).symm v ≠ v := by
  rw [ne_eq, Equiv.symm_apply_eq]
  exact Ne.symm (roll_ne v)

theorem rolls_ne (v : Fiber X P) : roll X P v ≠ (roll X P).symm v := by
  rcases v with ⟨u,i,j,b⟩
  cases b <;> simp [roll, step, shift_distinct]

theorem twin_ne_roll (π : Equiv.Perm (X × P)) (v : Fiber X P) :
    twin π v ≠ roll X P v := by
  intro h
  exact twin_other_layer π v ((congrArg layer h).trans (roll_layer v))

theorem twin_ne_inverse (π : Equiv.Perm (X × P)) (v : Fiber X P) :
    twin π v ≠ (roll X P).symm v := by
  intro h
  exact twin_other_layer π v ((congrArg layer h).trans (inverse_layer v))

def liftGraph (π : Equiv.Perm (X × P)) : SimpleGraph (Fiber X P) where
  Adj v w := roll X P v = w ∨ (roll X P).symm v = w ∨ twin π v = w
  symm := by
    constructor
    rintro v w (rfl|rfl|rfl)
    · exact .inr (.inl (Equiv.symm_apply_apply ..))
    · exact .inl (Equiv.apply_symm_apply ..)
    · exact .inr (.inr (twin_twice ..))
  loopless := ⟨by
    rintro v (e|e|e)
    · exact roll_ne v e
    · exact inverse_ne v e
    · exact twin_other_layer π v (congrArg layer e)⟩

theorem matching_lift (π : Equiv.Perm (X × P)) (z : X → B) :
    CutMatching (liftGraph π) (whole P z) := by
  have unique (v w : Fiber X P) (e : (liftGraph π).Adj v w)
      (d : whole P z v ≠ whole P z w) : twin π v = w := by
    rcases e with rfl|rfl|e
    · exact False.elim (d (congrArg z (roll_group v).symm))
    · exact False.elim (d (congrArg z (inverse_group v).symm))
    · exact e
  exact fun v w s e f d h => (unique v w e d).symm.trans (unique v s f h)

end StrictExchange
end
