module

public import StrictExchange.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

/-- The number of base vertices and sites per group.
    See `lem:dimensions`. -/
theorem dimensions (V : Type) [Fintype V] (k : ℕ) :
    Fintype.card (Board V k) = 16*k*Fintype.card V ∧
    factor (Option (Board V k)) = 200 * (16*k*Fintype.card V+2)^2 := by
  have count : Fintype.card (Board V k) = 16*k*Fintype.card V := by
    simp [Board]
    ring
  refine ⟨count,?_⟩
  rw [factor_eq]
  simp only [Fintype.card_option, count]

variable {V : Type} [Fintype V]

/-- Connected cubic bipartite encoding with a single undirected
    edge of gain. Each represented block is connected and every
    represented cut is a matching. See `thm:cubic`. -/
theorem cubic_encode (H : SimpleGraph V) {k h : ℕ} (hk : 3 ≤ k) (hh : 3 ≤ h)
    (le : h ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (LargeBoard V k)) (x : LargeBoard V k → Fin k)
      (route : Finset V → LargeBoard V k → Fin k),
      G.Connected ∧ CubicBipartite G ∧ Joined G x ∧ CutMatching G x ∧
      (∀ S, Witness H h S → Joined G (route S) ∧ CutMatching G (route S)) ∧
      Encoding H h (16 * Fintype.card V * factor (Option (Board V k)))
        (h * factor (Option (Board V k))) 2 G x route := by
  obtain ⟨F, _, sz⟩ := exists_superset_card_eq (s := ∅) (by simp) le
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #F by omega)
  let R : Design V k h := ⟨H, ⟨0, by omega⟩, by omega, hh, le, F, sz, a, ha⟩
  obtain ⟨conn, hubs, route⟩ := R.centres
  obtain ⟨L,sim⟩ := simulate R.network
  exact ⟨L, Design.start V k, R.trip, preserved sim conn, sim.cubic, preserve_hubs sim hubs,
    sim.matching _, fun S _ => ⟨preserve_hubs sim (route S), sim.matching _⟩,
    R.large_encoding hk sim⟩

end StrictExchange
end
