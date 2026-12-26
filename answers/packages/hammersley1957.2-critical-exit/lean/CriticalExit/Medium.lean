module

public import CriticalExit.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Finset.Union

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

open Filter
noncomputable section

/-- Finite outgoing lists include a two-way bond at both of its endpoints. -/
structure Medium (V I : Type*) where
  edge : I → Bond V
  outgoing : V → Finset I
  lists : ∀ x i, i ∈ outgoing x ↔ ∃ y, (edge i).allows x y

namespace Medium
variable {V I : Type*} (G : Medium V I)

def incident (B : Finset V) : Finset I := B.biUnion G.outgoing

def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => let B := ball x n
           B ∪ (G.incident B).biUnion fun i => {(G.edge i).tail, (G.edge i).head}

def layer (x : V) (n : ℕ) : Finset V := G.ball x (n+1) \ G.ball x n

def K (p : ℝ) (x : V) (n : ℕ) : Finset V → Finset V → ℝ :=
  closed G.edge (G.incident (G.ball x n)) p

def stay (x : V) (p : ℝ) (n : ℕ) : ℝ :=
  miss G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x

/-- The probability of a finite wet set is the supremum of the confinement
probabilities on the increasing balls. -/
def critical (x : V) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : ℝ, t < 1 → ∃ n, t < G.stay x p n}

/-- Supremum over all sources at distance n + 1, including an infinite value. -/
def response (p : ℝ) (n : ℕ) : EReal :=
  ⨆ x : V, (exits G.edge (G.incident (G.ball x n)) p (G.ball x n) (G.layer x n) x : EReal)

def cutPoint (x : V) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t : ℝ, t < 1 → ∃ n a,
    t < bill (G.ball x n) a x ∧
    ∀ C ⊆ G.ball x n, price (G.K p x n) (G.ball x n) a C ≤
      G.K p x n C (G.ball x n ∪ G.layer x n)}

/-- A common radius for the upper test and a possibly varying root for the lower test. -/
def passes (p : ℝ) : Prop :=
  (∀ t : ℝ, 1 < t → ∀ N : ℕ, ∃ n ≥ N, ∀ x, ∃ a, bill (G.ball x n) a x ≤ t ∧
    ∀ C ⊆ G.ball x n, demand (G.K p x n) (G.ball x n) (G.layer x n) C ≤
      price (G.K p x n) (G.ball x n) a C) ∧
  (∀ t : ℝ, t < 1 → ∃ N : ℕ, ∀ n ≥ N, ∃ x a, t < bill (G.ball x n) a x ∧
    ∀ C ⊆ G.ball x n, price (G.K p x n) (G.ball x n) a C ≤
      demand (G.K p x n) (G.ball x n) (G.layer x n) C)

end Medium
end
end CriticalExit
