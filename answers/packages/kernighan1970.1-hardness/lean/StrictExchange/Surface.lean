module

public import StrictExchange.Encoding

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StrictExchange

-- BEGIN SURFACE DEFINITIONS
/-- A group has a horizontal and a vertical vertex at each grid point. -/
abbrev Slot (P : Type) := Option P × Fin 10
abbrev Site (P : Type) := Slot P × Slot P × Bool
abbrev Fiber (X P : Type) := X × Site P

def factor (P : Type) [Fintype P] : ℕ := Fintype.card (Site P)

variable {X P B : Type}

def whole (P : Type) (x : X → B) : Fiber X P → B := x ∘ Prod.fst

def Mixed (y : Fiber X P → B) : Prop := ∃ u s t, y (u,s) ≠ y (u,t)

def Supported (y : Fiber X P → B) (z : X → B) : Prop :=
  ∀ u, ∃ s, y (u,s) = z u

def CutMatching (G : SimpleGraph X) (x : X → B) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → x u ≠ x v → x u ≠ x w → v = w

variable [Fintype X]

/-- Every vertex has degree three, and adjacent vertices have opposite colors. -/
def CubicBipartite (G : SimpleGraph X) : Prop :=
  (∀ u, #(univ.filter (G.Adj u)) = 3) ∧ ∃ χ : X → Bool, ∀ u v, G.Adj u v → χ u ≠ χ v

variable [Fintype P]

/-- Directed contacts have one source and one destination at each port.
    Parallel contacts and contacts within a group are allowed. -/
def wireCost (π : Equiv.Perm (X × P)) (z : X → B) : ℤ :=
  ∑ a, bit (z a.1 ≠ z (π a).1)

/-- Exact balanced simulation by a simple cubic bipartite graph.
    Every split assignment admits a whole rounding saving two or
    more undirected edges without introducing an absent label. -/
structure Simulation (π : Equiv.Perm (X × P)) (L : SimpleGraph (Fiber X P)) : Prop where
  cubic : CubicBipartite L
  groups : Joined L Prod.fst
  contacts : ∀ a, ∃ i j, L.Adj (a.1,i) ((π a).1,j)
  matching : ∀ {B : Type} (z : X → B), CutMatching L (whole P z)
  exact_cost : ∀ {B : Type} (z : X → B), cost L (whole P z) = 2 * wireCost π z
  round : ∀ {B : Type} [Fintype B] {n : ℕ} (y : Fiber X P → B),
    Balanced y (n * factor P) → Mixed y →
    ∃ z, Balanced z n ∧ Supported y z ∧ 2 * wireCost π z + 4 ≤ cost L y

/-- Use an extra port at each base vertex for a permutation of the base. -/
abbrev LargeBoard (V : Type) [Fintype V] (k : ℕ) :=
  Fiber (Board V k) (Option (Board V k))
-- END SURFACE DEFINITIONS

end StrictExchange
end
