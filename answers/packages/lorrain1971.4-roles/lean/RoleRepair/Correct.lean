module

public import RoleRepair.Decode

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RoleRepair


variable {V M : Type}

/-- With the partitions fixed, every fitting report agrees on incidences and product classes. See `thm:agreement`. -/
theorem agreement {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y (people X) (roles X)) (j : dist Y D (roles X) ≤ t) :
    X.tie = Y.tie ∧ ∀ m n, lift (roles X) (X.op (m,n)) (Y.op (m,n)) := by
  have q := (canonical X).1
  have e1 := (Nat.le_add_right _ _).trans e
  have e2 := (Nat.le_add_left _ _).trans e
  have j1 := (Nat.le_add_right _ _).trans j
  have j2 := (Nat.le_add_left _ _).trans j
  have r := liftEq q.role
  constructor
  · funext i
    obtain ⟨m,x,y⟩ := i
    apply uniform ident X.tie Y.tie (m,x,y)
      (block (roles X) m ×ˢ (block (people X) x ×ˢ block (people X) y))
    · intro k a
      obtain ⟨a,b⟩ := mem_product.mp a
      obtain ⟨b,c⟩ := mem_product.mp b
      exact ⟨q.link (neighbours.mp a) (neighbours.mp b) (neighbours.mp c),
        h.link (neighbours.mp a) (neighbours.mp b) (neighbours.mp c)⟩
    · rw [card_product,card_product]
      have s := triangle ident X.tie D.tie Y.tie
      rw [flip ident D.tie Y.tie] at s
      have u := lt_of_lt_of_le g.2.1 (Nat.mul_le_mul (g.1.1 x) (g.1.1 y))
      have v : 1 ≤ (block (roles X) m).card :=
        card_pos.mpr ⟨m,neighbours.mpr (q.role.refl m)⟩
      have z := Nat.mul_le_mul v (le_refl ((block (people X) x).card * (block (people X) y).card))
      rw [one_mul] at z
      omega
  · intro m n
    apply uniform r X.op Y.op (m,n) (block (roles X) m ×ˢ block (roles X) n)
    · intro k a
      obtain ⟨a,b⟩ := mem_product.mp a
      exact ⟨q.comp (neighbours.mp a) (neighbours.mp b),
        h.comp (neighbours.mp a) (neighbours.mp b)⟩
    · rw [card_product]
      have s := triangle r X.op D.op Y.op
      rw [flip r D.op Y.op] at s
      have u := lt_of_lt_of_le g.2.2.2.1 (Nat.mul_le_mul (g.1.2 m) (g.1.2 n))
      omega

end RoleRepair
