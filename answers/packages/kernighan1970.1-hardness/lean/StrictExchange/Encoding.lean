module

public import StrictExchange.Distances

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

include R in
theorem minor : 2*h < 16 * size V := by
  have := R.room
  have := R.large
  omega

theorem strict : Strict R.graph home (16 * size V) := by
  rintro y bal ⟨i,j,old⟩ diff
  by_contra! good
  rcases R.decode bal good with same | ⟨S,wit,eq⟩
  · exact diff same
  · exact breaks_blocks home_balanced (R.route_loss wit.1) R.minor
      (lt_of_lt_of_le (by decide : 0 < 3) R.large) eq i j old

theorem identify {S T : Finset V} (eq : Same (R.route S) (R.route T)) : S = T := by
  obtain ⟨σ, code⟩ := eq
  have identity (i : Fin k) : i = σ i := congrFun code (R.hub i)
  have same : R.route T = R.route S := by
    rw [code]
    exact funext fun v => (identity (R.route S v)).symm
  rw [← R.route_select T, same, R.route_select S]

theorem encoding : Encoding R.H h (16 * size V) h 2 R.graph home R.route where
  initial := home_balanced
  strict := R.strict
  tie := fun _ bal eq => R.no_tie bal eq
  realizes := fun _ wit => ⟨(R.realizes wit).1, (R.realizes wit).2.1⟩
  unique := fun _ _ _ _ same => R.identify same
  complete := fun _ bal good => R.improves bal good
  movement := fun _ wit => R.route_loss wit.1
  nearest := fun _ wit _ same => nearest home_balanced (R.route_loss wit.1) R.minor same

end Design

/-- A linear-size encoding for every label count, including bisection.
    All proper subcollections are strictly optimal and all improvements
    have the same gain. See `thm:encode`. -/
theorem encode (H : SimpleGraph V) {k h : ℕ} (hk : 2 ≤ k) (hh : 3 ≤ h)
    (le : h ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (Board V k)) (x : Board V k → Fin k) (route : Finset V → Board V k → Fin k),
      G.Connected ∧ Hubs G x ∧ (∀ S, Witness H h S → Hubs G (route S)) ∧
      Encoding H h (16 * Fintype.card V) h 2 G x route := by
  obtain ⟨F, _, sz⟩ := exists_superset_card_eq (s := ∅) (by simp) le
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #F by omega)
  let R : Design V k h := ⟨H, ⟨0, by omega⟩, hk, hh, le, F, sz, a, ha⟩
  obtain ⟨conn, hubs, route⟩ := R.centres
  exact ⟨R.graph, home, R.route, conn, hubs, fun S _ => route S, R.encoding⟩

end StrictExchange
end
