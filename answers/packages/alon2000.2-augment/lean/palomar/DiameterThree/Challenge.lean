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

open DiameterThree
open scoped Classical

namespace DiameterThreeChallenge

theorem select (V : Type) [Fintype V] (H : SimpleGraph V) :
    ∃ X, Thin H X ∧ X.card = (ports H).card := by sorry

theorem weighted (V : Type) [Fintype V] (H : SimpleGraph V)
    (c : V → ℕ) (M : ℕ) (hc : ∀ v, c v ≤ M) :
    Fintype.card V ≤ #H.edgeFinset + (ports H).card ∧
    traffic H c + 2*M^2*Fintype.card V ≤
      2*M*(∑ v, c v) + 2*M^2*(#H.edgeFinset + (ports H).card) := by sorry

theorem coverage (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (X : Finset V) (hd : Bounded G D) (ht : Thin H X) (hr : Three (G ⊔ H)) :
    (∀ v, hits (G ⊔ H) X v ≤ D+1) ∧
    (∑ v, hits (G ⊔ H) X v) ≤ X.card*(D+1) ∧
    X.card^2 ≤ X.card + (D+1)^3*X.card + traffic H (hits (G ⊔ H) X) := by sorry

theorem upper (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + 1 + (D+3)*(D+1)^2 := by sorry

theorem smallSet (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) :
    ∃ A, Dominates G A ∧ A.card ≤ (D+1)^2 := by sorry

theorem lift (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) (A : Finset V) (ha : Dominates G A) (k : ℕ) :
    Witness (Fintype.card V + k + 1) D (A.card + k) := by sorry

theorem cube (q k : ℕ) (hq : 0 < q) : Witness (q^3+k+1) (3*q) (q^2+k) := by sorry

theorem refutation (C d₀ : ℕ) :
    ∃ D ≥ d₀, ∀ N : ℕ, ∃ n ≥ N, ∃ b, Witness n D b ∧ b+C*D^2 < n := by sorry

theorem transfer (V : Type) [Fintype V] (G : SimpleGraph V) (d D n : ℕ)
    (hd : Bounded G d) (hr : Three G) (hle : d ≤ D) (hn : Fintype.card V < n) :
    ∃ b, Witness n D b ∧ b + Fintype.card V + 1 ≤ n + (d+1)^2 := by sorry

end DiameterThreeChallenge
