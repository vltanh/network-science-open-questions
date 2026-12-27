module

public import StrictExchange.Collisions

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B : Type}

def sail (G : SimpleGraph X) (τ : Equiv.Perm X) : X × Option X → X × Option X
  | (u,none) => (τ u,none)
  | (u,some v) => if G.Adj u v then (v,some u) else (u,some v)

theorem sail_back (G : SimpleGraph X) (τ : Equiv.Perm X) (a : X × Option X) :
    sail G τ.symm (sail G τ a) = a := by
  rcases a with ⟨u,_|v⟩
  · simp [sail]
  by_cases e : G.Adj u v
  · simp [sail, e, e.symm]
  · simp [sail, e]

def contactsOf (G : SimpleGraph X) (τ : Equiv.Perm X) : Equiv.Perm (X × Option X) where
  toFun := sail G τ
  invFun := sail G τ.symm
  left_inv := sail_back G τ
  right_inv := sail_back G τ.symm

def turn (a b c : X) : Equiv.Perm X :=
  (Equiv.swap a b).trans (Equiv.swap a c)

def triangle (x : X → B) (a b c : X) :=
  bit (x a ≠ x b) + bit (x b ≠ x c) + bit (x c ≠ x a)

theorem triangle_min (x : X → B) (a b c : X) (ne : x b ≠ x c) :
    2 ≤ triangle x a b c := by
  have t := bit_diff (x b) (x a) (x c)
  rw [bit_sym (x b) (x a), bit_sym (x a) (x c), bit_yes ne] at t
  rw [triangle, bit_yes ne]
  omega

variable [Fintype X]

theorem port_cost (G : SimpleGraph X) (x : X → B) (τ : Equiv.Perm X) :
    wireCost (contactsOf G τ) x = cost G x + ∑ u, bit (x u ≠ x (τ u)) := by
  rw [wireCost, Fintype.sum_prod_type, cost, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_option, add_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  by_cases e : G.Adj u v <;> simp [contactsOf, sail, e]

/-- Ordinary ports encode the ordered graph cost. One extra port
    per vertex implements a triangle. See `lem:ports`. -/
theorem turn_cost (G : SimpleGraph X) (x : X → B) {a b c : X}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    wireCost (contactsOf G (turn a b c)) x = cost G x + triangle x a b c := by
  rw [port_cost]
  have eq (u : X) : bit (x u ≠ x (turn a b c u)) =
      bit (u = a) * bit (x a ≠ x b) + bit (u = b) * bit (x b ≠ x c) +
      bit (u = c) * bit (x c ≠ x a) := by
    by_cases ha : u = a
    · simp [ha, turn, ab, ac, Equiv.swap_apply_of_ne_of_ne ab.symm bc]
    by_cases hb : u = b
    · simp [hb, turn, ab.symm, bc]
    by_cases hc : u = c
    · simp [hc, turn, ac.symm, bc.symm, Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
    simp [ha, hb, hc, turn, Equiv.swap_apply_of_ne_of_ne]
  simp only [eq, sum_add_distrib, ← sum_mul, bit_one, one_mul, triangle]

theorem wire_perm {P : Type} [Fintype P] (π : Equiv.Perm (X × P))
    (x : X → B) (σ : Equiv.Perm B) : wireCost π (σ ∘ x) = wireCost π x := by
  simp [wireCost, ne_eq]

end StrictExchange
end
