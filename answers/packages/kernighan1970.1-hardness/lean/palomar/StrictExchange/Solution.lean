module

public import StrictExchange.First

public section
open Finset
open StrictExchange

namespace StrictExchangeChallenge

variable {V X B : Type}

theorem encode [Fintype V] (H : SimpleGraph V) {k h : ℕ} (hk : 2 ≤ k) (hh : 3 ≤ h)
    (le : h ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (Board V k)) (x : Board V k → Fin k) (route : Finset V → Board V k → Fin k),
      G.Connected ∧ Hubs G x ∧ (∀ S, Witness H h S → Hubs G (route S)) ∧
      Encoding H h (16 * Fintype.card V) h 2 G x route := by
  exact StrictExchange.encode H hk hh le

theorem profile [Fintype X] [Fintype B]
    {H : SimpleGraph V} {h n r : ℕ} {g : ℤ} {G : SimpleGraph X} {x : X → B}
    {route : Finset V → X → B} (code : Encoding H h n r g G x route)
    {S : Finset V} (wit : Witness H h S) :
    distance x (route S) = (Fintype.card B : ℤ) * r := by
  exact StrictExchange.profile code wit

open scoped Classical

variable {P T : Type}

theorem simulate [Fintype X] [Fintype P] (π : Equiv.Perm (X × P)) :
    ∃ L : SimpleGraph (Fiber X P), Simulation π L := by
  exact StrictExchange.simulate π

theorem bisection_cost [Fintype X] (G : SimpleGraph X)
    (deg : ∀ u, #(univ.filter (G.Adj u)) = 3)
    (x : X → Bool) {n : ℕ} (bal : Balanced x n) :
    ∃ t : ℤ, cost G x = 6 * (n : ℤ) - 4 * t := by
  exact StrictExchange.bisection_cost G deg x bal

theorem matched_swap [Fintype X] (G : SimpleGraph X)
    (deg : ∀ u, #(univ.filter (G.Adj u)) = 3) (x : X → Bool)
    (matchCut : CutMatching G x) (cut : 4 ≤ cost G x) :
    ∃ u v, x u ≠ x v ∧ ¬G.Adj u v ∧ cost G (x ∘ Equiv.swap u v) = cost G x + 4 := by
  exact StrictExchange.matched_swap G deg x matchCut cut

theorem sharp_rounding :
    ∃ π : Equiv.Perm (Bool × Unit), ∀ L, Simulation π L →
      ∃ y : Fiber Bool Unit → Bool, Balanced y (1 * factor Unit) ∧ Mixed y ∧
        ∀ z : Bool → Bool, Balanced z 1 → cost L y = 2 * wireCost π z + 4 := by
  exact StrictExchange.sharp_rounding

theorem connected_union {G : SimpleGraph X} {L : SimpleGraph (X × T)}
    (groups : Joined L Prod.fst)
    (bridges : ∀ u v, G.Adj u v → ∃ i j, L.Adj (u,i) (v,j))
    (S : Set X) (conn : (G.induce S).Connected) :
    (L.induce {p | p.1 ∈ S}).Connected := by
  exact StrictExchange.connected_union groups bridges S conn

theorem recover [Fintype X] [Fintype P] [Fintype B] {π : Equiv.Perm (X × P)} {L : SimpleGraph (Fiber X P)} {n : ℕ}
    (sim : Simulation π L) (x : X → B)
    (lower : ∀ z : X → B, Balanced z n → wireCost π x - 1 ≤ wireCost π z)
    (y : Fiber X P → B) :
    (Balanced y (n * factor P) ∧ cost L y ≤ cost L (whole P x)) ↔
    ∃ z, Balanced z n ∧ wireCost π z ≤ wireCost π x ∧ y = whole P z := by
  exact StrictExchange.recover sim x lower y

theorem dimensions (V : Type) [Fintype V] (k : ℕ) :
    Fintype.card (Board V k) = 16*k*Fintype.card V ∧
    factor (Option (Board V k)) = 200 * (16*k*Fintype.card V+2)^2 := by
  exact StrictExchange.dimensions V k

theorem cubic_encode [Fintype V] (H : SimpleGraph V) {k h : ℕ} (hk : 3 ≤ k) (hh : 3 ≤ h)
    (le : h ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (LargeBoard V k)) (x : LargeBoard V k → Fin k)
      (route : Finset V → LargeBoard V k → Fin k),
      G.Connected ∧ CubicBipartite G ∧ Joined G x ∧ CutMatching G x ∧
      (∀ S, Witness H h S → Joined G (route S) ∧ CutMatching G (route S)) ∧
      Encoding H h (16 * Fintype.card V * factor (Option (Board V k)))
        (h * factor (Option (Board V k))) 2 G x route := by
  exact StrictExchange.cubic_encode H hk hh le

variable {U I : Type} {w : ℕ}

theorem first_bijection [Fintype I] (φ : Formula U I w) (many : 2 ≤ Fintype.card I)
    (seen : ∀ v, ∃ i, ∀ j, (φ i j).1 = v) :
    Set.BijOn (positions φ) {x | ∀ i, ∃ j, TrueAt φ x i j}
      {s | Witness (agreement φ) (Fintype.card I) s} := by
  exact StrictExchange.first_bijection φ many seen

end StrictExchangeChallenge
