module

public import StrictExchange.Ports

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

def adjust : Equiv.Perm (Board V k) :=
  turn (inl R.special) (R.hub R.second) (R.hub R.root)

abbrev network := contactsOf R.graph R.adjust

def chargeTriangle (y : Plan V k) :=
  triangle y (inl R.special) (R.hub R.second) (R.hub R.root)

theorem network_cost (y : Plan V k) :
    wireCost R.network y = cost R.graph y + R.chargeTriangle y :=
  turn_cost _ y (by simp [hub]) (by simp [hub]) (by simp [hub, R.second_ne])

theorem start_charge : R.chargeTriangle home = 2 := by
  simp [chargeTriangle, triangle, special, R.second_ne, Ne.symm R.second_ne]

theorem depart (S : Finset V) :
    R.route S (inl R.special) = advance k R.second := by
  simp [special, route, pick, R.second_ne, R.marked]

theorem end_charge (hk : 3 ≤ k) (S : Finset V) : R.chargeTriangle (R.route S) = 3 := by
  have diff : R.root ≠ advance k R.second := Ne.symm (advance_twice hk R.root)
  rw [chargeTriangle, triangle, R.depart]
  have x (i : Fin k) : R.route S (R.hub i) = i := rfl
  rw [x, x, bit_yes (advance_ne R.many _), bit_yes R.second_ne, bit_yes diff]
  rfl

theorem triangle_nn (y : Plan V k) : 0 ≤ R.chargeTriangle y :=
  add_nonneg (add_nonneg (bit_nn _) (bit_nn _)) (bit_nn _)

theorem charge_min (fixed : Fixed y) : 2 ≤ R.chargeTriangle y := by
  apply triangle_min
  unfold hub
  rw [fixed, fixed]
  exact R.second_ne

/-- At a clique route the marked mover changes the triangle cost
    from two to three, leaving a gain of one contact.
    See `lem:charge`. -/
theorem wire_gain (hk : 3 ≤ k) (wit : Witness R.H h S) :
    wireCost R.network home - wireCost R.network (R.route S) = 1 := by
  rw [R.network_cost, R.network_cost, R.start_charge, R.end_charge hk]
  have := (R.realizes wit).2.1
  omega

theorem base_good (bal : Balanced y (16 * size V)) (al : Aligned y)
    (good : wireCost R.network y ≤ wireCost R.network home) :
    cost R.graph y ≤ cost R.graph home := by
  rw [R.network_cost, R.network_cost, R.start_charge] at good
  have nn := R.triangle_nn y
  have three : 3 ≤ (size V : ℤ) := by exact_mod_cast R.big
  have := R.charge_min (R.near_fixed bal al (by omega))
  omega

/-- The adjustment excludes every assignment except the original
    nonworse classes, including when the input has order three.
    See `lem:wire-class`. -/
theorem wire_decode (bal : Balanced y (16 * size V))
    (good : wireCost R.network y ≤ wireCost R.network home) :
    Same home y ∨ ∃ S, Witness R.H h S ∧ Same (R.route S) y := by
  obtain ⟨σ, al⟩ := align bal
  have e := R.base_good (bal.relabel σ) al ((wire_perm _ _ σ).trans_le good)
  rw [cost_perm] at e
  exact R.decode bal e

theorem wire_lower (hk : 3 ≤ k) (bal : Balanced y (16 * size V)) :
    wireCost R.network home - 1 ≤ wireCost R.network y := by
  by_cases h : wireCost R.network y ≤ wireCost R.network home
  · rcases R.wire_decode bal h with ⟨σ,rfl⟩|⟨S,wit,σ,rfl⟩
    · rw [wire_perm]
      omega
    · rw [wire_perm]
      have := R.wire_gain hk wit
      omega
  · omega

end Design

end StrictExchange
end
