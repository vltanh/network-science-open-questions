module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Real.Sqrt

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

theorem mooreBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + moore D := by sorry

theorem excessBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    let t := Fintype.card V - moore D
    t * D^2 ≤ (t + 4*D) * (#H.edgeFinset + moore D - Fintype.card V) + 16*D*t := by sorry

theorem spokesTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V)
    (o : V) (B : Finset V) (hb : Spokes G o B) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (B.card + k) := by sorry

theorem connectedTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (D*(D-1) + k) := by sorry

theorem connectedCube (q k : ℕ) (hq : 2 ≤ q) :
    ExactWitness (q^3 + k) (3*(q-1)) ((q-1)^2 + k) := by sorry

theorem extremal (n D : ℕ) (hD : 7 ≤ D) (hn : coreOrder D ≤ n) :
    coreOrder D - D*(D-1) ≤ savings ConnectedWitness n D ∧
    savings ConnectedWitness n D ≤ savings Witness n D ∧
    savings Witness n D ≤ min n (moore D) := by sorry

theorem uniformAsymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n : ℕ, 0 < n →
      (1 - ε) * (min n (D^3) : ℕ) ≤ (savings ConnectedWitness n D : ℝ) ∧
      savings ConnectedWitness n D ≤ savings Witness n D ∧
      savings Witness n D ≤ min n (moore D) := by sorry

theorem quadraticImpossible (C : ℝ) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n ≥ D^3, ∃ b, ExactWitness n D b ∧
      (b : ℝ) + C * (D:ℝ)^2 < n := by sorry

/-- Connected graphs of actual maximum degree D can save at least D³/27 additions. See `thm:cubicSaving`. -/
theorem cubicSaving (D n : ℕ) (hD : 3 ≤ D) (hn : (D/3+1)^3 ≤ n) :
    ∃ b, ExactWitness n D b ∧ 27*b + D^3 ≤ 27*n := by sorry

/-- An augmentation cost near the Moore bound, uniform in the starting order. See `thm:robustMoore`. -/
theorem robustMoore (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Bounded G D → Three (G ⊔ H) →
      let n : ℝ := Fintype.card V
      let t : ℝ := n - moore D
      n * (t + (1 / Real.sqrt 8 - ε) * Real.sqrt D) ≤
        2 * (#H.edgeFinset : ℝ) * ((1+ε)*(D:ℝ)^2 + (D+1:ℝ)*max t 0) := by sorry

/-- The saving has a uniform deficit of order at least the square root of the degree. See `thm:savingDefect`. -/
theorem savingDefect (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ,
      (savings Witness n D : ℝ) + (1 / Real.sqrt 8 - ε) * Real.sqrt D ≤ moore D := by sorry

/-- At Moore order the number of added edges grows at least as D to the power 3/2. See `thm:mooreCost`. -/
theorem mooreCost (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Fintype.card V = moore D → Bounded G D → Three (G ⊔ H) →
      (1 / (2 * Real.sqrt 8) - ε) * D * Real.sqrt D ≤ (#H.edgeFinset : ℝ) := by sorry

/-- Every positive order below any fixed fraction of D³ admits a diameter-three graph. See `thm:prescribedOrder`. -/
theorem prescribedOrder (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (1-ε)*(D:ℝ)^3 →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ Bounded G D ∧ Three G := by sorry

/-- Exact range of counterexamples to a proposed additive saving bound below any fixed fraction of D³. See `thm:exactCriterion`. -/
theorem exactCriterion (c : ℝ) (hc : c < 1) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ, ∀ B : ℝ, B ≤ c*(D:ℝ)^3 →
      ((∃ b, ExactWitness n D b ∧ (b:ℝ) + B < n) ↔ D < n ∧ B < n) := by sorry

end DiameterThreeChallenge
