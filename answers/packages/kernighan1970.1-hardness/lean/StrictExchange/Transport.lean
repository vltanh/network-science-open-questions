module

public import StrictExchange.Recovery

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

abbrev ports (V : Type) [Fintype V] (k : ℕ) := Option (Board V k)

abbrev copies (V : Type) [Fintype V] (k : ℕ) := factor (ports V k)

abbrev start (V : Type) [Fintype V] (k : ℕ) : LargeBoard V k → Fin k :=
  whole (ports V k) home

abbrev trip (S : Finset V) : LargeBoard V k → Fin k :=
  whole (ports V k) (R.route S)

theorem initial_large :
    Balanced (start V k) (16 * size V * copies V k) :=
  (whole_balanced _).mpr home_balanced

theorem departures (wit : Witness R.H h S) (i : Fin k) :
    lost (start V k) (R.trip S) i i = (↑(h * copies V k) : ℤ) := by
  rw [start, trip, whole_lost, R.route_loss wit.1, Nat.cast_mul]

include R in
theorem minority : 2 * (h * copies V k) < 16 * size V * copies V k := by
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right R.minor (factor_pos _)

include R in
theorem moved : 0 < h * copies V k :=
  Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 3) R.large) (factor_pos _)

variable {L : SimpleGraph (LargeBoard V k)} {a : LargeBoard V k → Fin k}
    (hk : 3 ≤ k) (sim : Simulation R.network L)

include hk sim

theorem trip_gain (wit : Witness R.H h S) :
    cost L (start V k) - cost L (R.trip S) = 2 := by
  rw [start, trip, sim.exact_cost, sim.exact_cost]
  have := R.wire_gain hk wit
  omega

theorem large_decode (bal : Balanced a (16 * size V * copies V k))
    (good : cost L a ≤ cost L (start V k)) :
    Same (start V k) a ∨ ∃ S, Witness R.H h S ∧ Same (R.trip S) a := by
  obtain ⟨z,bz,e,rfl⟩ := (recover sim home (fun _ => R.wire_lower hk) a).mp ⟨bal,good⟩
  rcases R.wire_decode bz e with same|⟨S,wit,same⟩
  · exact .inl (whole_same.mpr same)
  · exact .inr ⟨S,wit,whole_same.mpr same⟩

theorem strict_large : Strict L (start V k) (16 * size V * copies V k) := by
  rintro a bal ⟨i,j,old⟩ diff
  by_contra! good
  rcases R.large_decode hk sim bal good with same|⟨S,wit,same⟩
  · exact diff same
  · exact breaks_blocks initial_large (R.departures wit) R.minority R.moved same i j old

theorem no_tie_large (bal : Balanced a (16 * size V * copies V k))
    (eq : cost L a = cost L (start V k)) : Same (start V k) a := by
  rcases R.large_decode hk sim bal eq.le with same|⟨S,wit,σ,rfl⟩
  · exact same
  · rw [cost_perm] at eq
    have := R.trip_gain hk sim wit
    omega

theorem found_large (bal : Balanced a (16 * size V * copies V k))
    (e : cost L a < cost L (start V k)) :
    ∃ S, Witness R.H h S ∧ Same (R.trip S) a := by
  rcases R.large_decode hk sim bal e.le with ⟨σ,rfl⟩|found
  · rw [cost_perm] at e
    exact (lt_irrefl _ e).elim
  · exact found

theorem large_encoding :
    Encoding R.H h (16 * size V * copies V k) (h * copies V k) 2 L (start V k) R.trip where
  initial := initial_large
  strict := R.strict_large hk sim
  tie := fun _ bal eq => R.no_tie_large hk sim bal eq
  realizes := fun _ wit =>
    ⟨(whole_balanced _).mpr (R.realizes wit).1, R.trip_gain hk sim wit⟩
  unique := fun _ _ _ _ same => R.identify (whole_same.mp same)
  complete := fun _ bal e => R.found_large hk sim bal e
  movement := fun _ wit => R.departures wit
  nearest := fun _ wit _ same => nearest initial_large (R.departures wit) R.minority same

end Design

end StrictExchange
end
