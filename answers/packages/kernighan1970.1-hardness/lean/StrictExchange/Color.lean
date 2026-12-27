module

public import StrictExchange.Roll

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

variable [Fintype P]

def parity (a : Cell X P) := oddSlot a.2.1 ^^ oddSlot a.2.2

theorem parity_preserved (π : Equiv.Perm (X × P)) (a : Cell X P) :
    parity (wiring π a) = parity a := by
  change parity (redirect π a) = _
  rcases cell_cases a with out|⟨t,rfl⟩
  · rw [redirect_other _ out]
  · rw [redirect_at]
    simp [parity, atPort, jack]

def tint (v : Fiber X P) := parity (face v) ^^ layer v

theorem flip_roll (v : Fiber X P) : tint (roll X P v) ≠ tint v := by
  rcases v with ⟨u,i,j,b⟩
  cases b <;> simp only [roll_v, roll_h, tint, parity, layer, face, ne_eq, Bool.xor_left_inj,
    Bool.xor_right_inj] <;> exact alternate _

theorem flip_twin (π : Equiv.Perm (X × P)) (v : Fiber X P) : tint (twin π v) ≠ tint v := by
  have back (a : Cell X P) : parity ((wiring π).symm a) = parity a := by
    rw [← parity_preserved π ((wiring π).symm a), Equiv.apply_symm_apply]
  rw [← tile_face v]
  cases layer v <;> simp only [twin_h, twin_v, tint, face_tile, layer_tile,
    parity_preserved, back, ne_eq, Bool.xor_right_inj] <;> decide

variable [Fintype X]

theorem neighbors (π : Equiv.Perm (X × P)) (v : Fiber X P) :
    univ.filter ((liftGraph π).Adj v) =
      {twin π v, roll X P v, (roll X P).symm v} := by
  apply Finset.ext
  intro w
  rw [Finset.mem_filter, mem_insert, mem_insert, mem_singleton]
  simp only [mem_univ, true_and]
  change (_ ∨ _ ∨ _) ↔ _
  rw [← or_assoc, or_comm]
  simp only [@eq_comm _ w]

theorem cubic_lift (π : Equiv.Perm (X × P)) : CubicBipartite (liftGraph π) := by
  constructor
  · intro v
    rw [neighbors, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rolls_ne]
    · simp [twin_ne_roll, twin_ne_inverse]
  · refine ⟨tint, ?_⟩
    rintro v w (rfl|rfl|rfl)
    · exact (flip_roll _).symm
    · simpa using flip_roll ((roll X P).symm v)
    · exact (flip_twin π _).symm

end StrictExchange
end
