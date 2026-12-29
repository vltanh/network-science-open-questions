module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DiameterThree

variable {V : Type} [Fintype V]

def Bounded (G : SimpleGraph V) (D : ℕ) := ∀ v, G.degree v ≤ D

def Step (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

def Three (G : SimpleGraph V) :=
  ∀ x y, ∃ u v, Step G x u ∧ Step G u v ∧ Step G v y

def Dominates (G : SimpleGraph V) (A : Finset V) :=
  ∀ x, ∃ a ∈ A, Step G x a

def Witness (n D b : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (G H : SimpleGraph W),
    Fintype.card W = n ∧ Bounded G D ∧
    (∀ x y, H.Adj x y → ¬ G.Adj x y) ∧ #H.edgeFinset ≤ b ∧ Three (G ⊔ H)

def ports (H : SimpleGraph V) : Finset V :=
  univ.filter fun v => H.degree v = 0 ∨ ∃ x, H.Adj v x ∧ H.degree x = 1

def Thin (H : SimpleGraph V) (X : Finset V) :=
  (∀ x ∈ X, H.degree x ≤ 1) ∧ (∀ v, #(X.filter (H.Adj v)) ≤ 1)

def charge (H : SimpleGraph V) (u v : V) : ℕ :=
  (if H.degree u = 1 then 1 else 0) + (if H.degree v = 1 then 0 else 1)

def loadAt (H : SimpleGraph V) (u : V) :=
  ∑ v ∈ H.neighborFinset u, charge H u v

def traffic (H : SimpleGraph V) (c : V → ℕ) :=
  ∑ u, ∑ v ∈ H.neighborFinset u, c u * c v

def hits (G : SimpleGraph V) (X : Finset V) (v : V) := #(X.filter (G.Adj v))

end DiameterThree
-- END SHARED DEFINITIONS
