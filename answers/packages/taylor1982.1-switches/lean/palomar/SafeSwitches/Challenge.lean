module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Tauto

/-!
# Switching towards higher degrees under vertex connectivity

The transfer permits a prescribed new neighbour at a vertex. The reduction
lifts paths from smaller orders when the initial degrees rule out small
separated shores. The threshold theorem takes Taylor's two-connected
theorem as an explicit hypothesis.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SafeSwitches

variable {V : Type} [DecidableEq V]

abbrev Graph (V : Type) := V → V → Prop

def Simple (G : Graph V) : Prop :=
  (∀ a b, G a b → G b a) ∧ (∀ a, ¬G a a)

def nbr (W : Finset V) (G : Graph V) (a : V) : Finset V :=
  W.filter (G a)

def degree (W : Finset V) (G : Graph V) (a : V) : ℕ :=
  (nbr W G a).card

/-- The exterior vertex boundary within the active labels. -/
def bd (W : Finset V) (G : Graph V) (A : Finset V) : Finset V :=
  (W \ A).filter fun b => ∃ a ∈ A, G a b

def far (W : Finset V) (G : Graph V) (A : Finset V) : Finset V :=
  W \ (A ∪ bd W G A)

/-- Every nonempty shore with vertices beyond its boundary has at least k
    neighbours. This is vertex connectivity on the graph induced by W. -/
def Strong (W : Finset V) (k : ℕ) (G : Graph V) : Prop :=
  k < W.card ∧ ∀ A ⊆ W, A.Nonempty → (far W G A).Nonempty → k ≤ (bd W G A).card

def Good (W : Finset V) (k : ℕ) (G : Graph V) : Prop :=
  Simple G ∧ Strong W k G

def ends (x y a b : V) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

def plus (G : Graph V) (x y : V) : Graph V :=
  fun a b => G a b ∨ ends x y a b

def minus (G : Graph V) (x y : V) : Graph V :=
  fun a b => G a b ∧ ¬ends x y a b

def shift (G : Graph V) (u v x : V) : Graph V :=
  plus (minus G u x) v x

/-- Replace ux and vy by vx and uy. -/
def swapEdges (G : Graph V) (u v x y : V) : Graph V :=
  minus (plus (shift G u v x) u y) v y

/-- A neighbour of u other than v which is not adjacent to v. -/
def only (W : Finset V) (G : Graph V) (u v : V) : Finset V :=
  ((nbr W G u).erase v) \ nbr W G v

def Legal (W : Finset V) (G : Graph V) (u v x y : V) : Prop :=
  u ∈ W ∧ v ∈ W ∧ u ≠ v ∧ x ∈ only W G u v ∧ y ∈ only W G v u

/-- A walk of the indicated length. Reversal and concatenation allow either
    direction of a switch and preserve the length accounting. -/
inductive Route (W : Finset V) (k : ℕ) : Graph V → Graph V → ℕ → Prop
  | stay {G} : Good W k G → Route W k G G 0
  | move {G u v x y} : Good W k G → Legal W G u v x y →
      Good W k (swapEdges G u v x y) → Route W k G (swapEdges G u v x y) 1
  | back {G H n} : Route W k G H n → Route W k H G n
  | join {G H J m n} : Route W k G H m → Route W k H J n → Route W k G J (m+n)

/-- A permitted tie breaking among the highest degrees off x. -/
def Top (W : Finset V) (d : V → ℕ) (x : V) (A : Finset V) : Prop :=
  A ⊆ W.erase x ∧ A.card = d x ∧
    ∀ u ∈ W.erase x, u ∉ A → ∀ v ∈ A, d u ≤ d v

/-- Fixed degrees on W and fixed adjacency everywhere else. -/
def Same (W : Finset V) (G H : Graph V) : Prop :=
  (∀ a ∈ W, degree W G a = degree W H a) ∧
  (∀ a, a ∉ W → ∀ b, G a b ↔ H a b)

/-- In every small set of size i some degree is at least k+i-1. -/
def Profile (W : Finset V) (k s : ℕ) (d : V → ℕ) : Prop :=
  ∀ A ⊆ W, A.Nonempty → A.card ≤ s → ∃ a ∈ A, k + A.card ≤ d a + 1

def Hubs (W : Finset V) (s : ℕ) (d : V → ℕ) : Finset V :=
  W.filter fun a => W.card ≤ d a + 1 + s

/-- The labelled two-connected switch theorem used as an external input. -/
def TaylorTwo (V : Type) [DecidableEq V] : Prop :=
  ∀ (W : Finset V) (G H : Graph V), Good W 2 G → Good W 2 H →
    Same W G H → ∃ n, Route W 2 G H n

end SafeSwitches
-- END SHARED DEFINITIONS

open SafeSwitches
open scoped Classical

namespace SafeSwitchesChallenge

variable {V : Type} [DecidableEq V]

theorem transfer (W : Finset V) (q : ℕ) (G : Graph V) (u v x : V)
    (hg : Good W (q+1) G) (hu : u ∈ W) (hv : v ∈ W)
    (hx : x ∈ only W G u v) (hd : degree W G u ≤ degree W G v) :
    ∃ y, Legal W G u v x y ∧ Good W (q+1) (swapEdges G u v x y) := by sorry

theorem normalize (W : Finset V) (q : ℕ) (G : Graph V) (x : V) (A : Finset V)
    (hg : Good W (q+1) G) (hx : x ∈ W) (ha : Top W (degree W G) x A) :
    ∃ H, Route W (q+1) G H (A \ nbr W G x).card ∧ nbr W H x = A := by sorry

theorem peel (W : Finset V) (q s : ℕ) (G : Graph V) (v : V)
    (hs : Simple G) (hv : v ∈ Hubs W s (degree W G))
    (hp : Profile W (q+1) s (degree W G)) :
    Strong W (q+1) G ↔ Strong (W.erase v) q G := by sorry

theorem reduction (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ (R : Finset V) (J K : Graph V), R ⊆ W ∧ R.card + m = W.card ∧
      Good R 2 J ∧ Good R 2 K ∧ Same R J K ∧
      ((∃ n, Route R 2 J K n) → ∃ n, Route W (m+2) G H n) := by sorry

theorem threshold (base : TaylorTwo V) (W : Finset V) (m s : ℕ) (G H : Graph V)
    (hg : Good W (m+2) G) (hh : Good W (m+2) H) (he : Same W G H)
    (hp : Profile W (m+2) s (degree W G))
    (ht : m ≤ (Hubs W s (degree W G)).card) :
    ∃ n, Route W (m+2) G H n := by sorry

end SafeSwitchesChallenge
