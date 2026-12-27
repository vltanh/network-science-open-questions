module

public import BalancedExchange.Radius

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {i j : B} {n : ℕ}

def row (x : B × Fin n) : B := x.1

def switchRow (i j : B) (r : Fin n) (x : B) :=
  if r.val % 2 = 1 then if x = i then j else if x = j then i else x else x

def striped (i j : B) (x : B × Fin n) := switchRow i j x.2 x.1

theorem slot_balance (a : Fin n → B → B) (inv : ∀ t x, a t (a t x) = x) :
    Balanced (fun x : B × Fin n => a x.2 x.1) n := by
  intro b
  let f (r : Fin n) := (a r b, r)
  have inj : Function.Injective f := fun x y h => congrArg Prod.snd h
  have eq : block (fun x : B × Fin n => a x.2 x.1) b = univ.image f := by
    ext ⟨x,r⟩
    rw [in_block]
    constructor
    · intro h
      refine mem_image.mpr ⟨r, mem_univ r, ?_⟩
      change a r x = b at h
      simp only [f, ← h, inv]
    · intro h
      obtain ⟨t, _, ht⟩ := mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      exact inv _ _
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem rows_balanced (n : ℕ) : Balanced (row (B := B) (n := n)) n :=
  slot_balance (fun _ x => x) fun _ _ => rfl

theorem stripes_balanced (n : ℕ) (i j : B) : Balanced (striped (n := n) i j) n := by
  apply slot_balance (switchRow i j)
  intro r x
  unfold switchRow
  split_ifs <;> grind

def leftSlot (t : Fin (n/2)) : Fin n := ⟨2*t.val, by omega⟩

def rightSlot (t : Fin (n/2)) : Fin n := ⟨2*t.val+1, by omega⟩

def patch (i j : B) (t : Fin (n/2)) : Finset (B × Fin n) :=
  univ.filter fun u => (u.1 ≠ j ∧ u.2 = leftSlot t) ∨ (u.1 = i ∧ u.2 = rightSlot t)

theorem mem_patch {x : B × Fin n} {t : Fin (n/2)} :
    x ∈ patch i j t ↔ (x.1 ≠ j ∧ x.2 = leftSlot t) ∨ (x.1 = i ∧ x.2 = rightSlot t) := by
  simp [patch]

omit [DecidableEq B] [Fintype B] in
theorem different (s t : Fin (n/2)) : leftSlot s ≠ rightSlot t := by
  intro h
  have := congrArg Fin.val h
  simp only [leftSlot, rightSlot] at this
  omega

theorem same_patch {x : B × Fin n} {s t : Fin (n/2)}
    (hx : x ∈ patch i j s) (hx' : x ∈ patch i j t) : s = t := by
  rw [mem_patch] at hx hx'
  apply Fin.ext
  rcases hx with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases hx' with ⟨_, b⟩ | ⟨_, b⟩ <;>
    have h := congrArg Fin.val (a.symm.trans b) <;>
    simp only [leftSlot, rightSlot] at h <;> omega

theorem patch_inj (i j : B) : Function.Injective (patch (n := n) i j) := by
  intro s t h
  have mem : (i, rightSlot s) ∈ patch i j s := mem_patch.mpr (Or.inr ⟨rfl, rfl⟩)
  exact same_patch mem (h ▸ mem)

end BalancedExchange
