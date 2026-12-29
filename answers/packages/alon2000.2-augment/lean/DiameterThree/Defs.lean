module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Basic.Real.Basic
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

/-- Order of the breadth-first tree of depth three and degree bound D. -/
def moore (D : ℕ) : ℕ := 1 + D + D*(D-1) + D*(D-1)^2

/-- Maximum order with no added edges. -/
def coreOrder (D : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Fintype.card W = n ∧ Bounded G D ∧ Three G}

/-- The starting graph is connected. -/
def ConnectedWitness (n D b : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G H : SimpleGraph W),
    Fintype.card W = n ∧ Bounded G D ∧ G.Connected ∧
    (∀ x y, H.Adj x y → ¬ G.Adj x y) ∧ #H.edgeFinset ≤ b ∧ Three (G ⊔ H)

/-- A connected starting graph of actual maximum degree D. -/
def ExactWitness (n D b : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G H : SimpleGraph W),
    Fintype.card W = n ∧ Bounded G D ∧ (∃ v, G.degree v = D) ∧ G.Connected ∧
    (∀ x y, H.Adj x y → ¬ G.Adj x y) ∧ #H.edgeFinset ≤ b ∧ Three (G ⊔ H)

/-- The largest saving at a given order and degree bound. -/
def savings (test : ℕ → ℕ → ℕ → Prop) (n D : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ b, b + s ≤ n ∧ test n D b}

/-- With spokes to B, every vertex of the core is within two steps of o. -/
def Spokes (G : SimpleGraph V) (o : V) (B : Finset V) : Prop :=
  ∀ x, ∃ v, Step G x v ∧ (Step G v o ∨ v ∈ B)

end DiameterThree
-- END SHARED DEFINITIONS
