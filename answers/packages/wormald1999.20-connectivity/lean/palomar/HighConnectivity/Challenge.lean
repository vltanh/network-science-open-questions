module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace HighConnectivity

variable {V : Type}

/-- A symmetric irreflexive relation inducing a regular graph on U. -/
def regular (G : V → V → Prop) (U : Finset V) (d : ℕ) : Prop :=
  (∀ v, ¬G v v) ∧ (∀ v w, G v w → G w v) ∧ ∀ v ∈ U, (U.filter (G v)).card = d

/-- Vertices of U outside S that have a neighbor in S. -/
def boundary (G : V → V → Prop) (U S : Finset V) : Finset V :=
  (U \ S).filter fun w => ∃ v ∈ S, G w v

/-- Count the crossing edges by the endpoints outside S. -/
def cut (G : V → V → Prop) (U S : Finset V) : ℕ :=
  ∑ v ∈ boundary G U S, (S.filter (G v)).card

/-- A strict lower bound on the edge expansion. -/
def expands (G : V → V → Prop) (U : Finset V) (ε : ℝ) : Prop :=
  ∀ S ⊆ U, 0 < S.card → 2*S.card ≤ U.card → ε * S.card < (cut G U S : ℝ)

/-- A path with both ends and all intermediate vertices in the surviving set. -/
def path (G : V → V → Prop) (Y : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun v w => v ∈ Y ∧ w ∈ Y ∧ G v w

/-- Vertex connectivity at least d on U. -/
def connected (G : V → V → Prop) (U : Finset V) (d : ℕ) : Prop :=
  d < U.card ∧ ∀ X ⊆ U, X.card < d →
    ∀ x ∈ U \ X, ∀ y ∈ U \ X, path G (U \ X) x y

end HighConnectivity
-- END SHARED DEFINITIONS

open HighConnectivity
open scoped Classical

namespace HighConnectivityChallenge

theorem generator {I V : Type} (E : Finset I) (U : Finset V)
    (x y : I → V) (w : I → ℝ) (q r : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ h : V → ℝ, ∑ e ∈ E, w e * (h (x e) + h (y e)) = ∑ v ∈ U, q v * h v)
    (hr : ∀ v ∈ U, (q v - 1) * (r v ^ 2 - 1) ≤ 0) :
    ∑ e ∈ E, w e * (r (x e) * r (y e) - 1) ≤ (∑ v ∈ U, (r v ^ 2 - 1)) / 2 := by sorry

theorem hitting (k d a h x u : ℝ) (hd : 0 ≤ d) (ha : 0 < a)
    (hhk : h ≤ k) (hx : x ≤ k^2/2)
    (hu : h * (a-d) - x ≤ u) :
    h - (d*k+k^2/2)/a ≤ u/a := by sorry

theorem trim (d b k e ε : ℝ) (hd : 3 ≤ d) (he : e ≤ 1)
    (hε : ε ≤ 1) (hb : b ≤ ε*k) : b - d + 2*e ≤ ε*(k-1) := by sorry

theorem internal (r j h : ℕ) (hr : r ≤ j) (hi : 3*r ≤ 2*j+h) :
    6*r ≤ 5*j + min j (2*h) := by sorry

theorem contacts (d r j h : ℕ) (hd : 3 ≤ d) (hh : h < d)
    (hi : d*r ≤ h+2*j) (he : d*r ≤ h+j+r*(r-1)/2) :
    6*r ≤ 5*j ∨ (r = 1 ∧ j = 1 ∧ h+1 = d) := by sorry

theorem exponent (d k : ℕ) (hd : 3 ≤ d) (hk : 2 ≤ k) (x : ℕ → ℝ)
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => x n ^ d / x n ^ ((d-1)*k)) Filter.atTop (nhds 0) := by sorry

theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by sorry

theorem expansionStep (q t a x w : ℝ) (hq : 0 < q)
    (ha : 0 < a) (he : t ≤ a*q/2) (hx : 2*a*q ≤ x) (hw : 2*w + t = x) :
    a*q/2 ≤ w := by sorry

theorem neighborhood {V : Type} (G : V → V → Prop) (U : Finset V)
    (d : ℕ) (ε : ℝ) (hr : regular G U d) (hx : expands G U ε)
    (hb : ∀ S ⊆ U, 2 ≤ S.card → ε*S.card < (d:ℝ)^2 → d ≤ (boundary G U S).card)
    (S : Finset V) (hs : S ⊆ U) (hne : 0 < S.card) (hh : 2*S.card ≤ U.card) :
    d ≤ (boundary G U S).card := by sorry

theorem vertexConnectivity {V : Type} (G : V → V → Prop) (U : Finset V)
    (d : ℕ) (ε : ℝ) (hn : d < U.card) (hr : regular G U d) (hx : expands G U ε)
    (hb : ∀ S ⊆ U, 2 ≤ S.card → ε*S.card < (d:ℝ)^2 → d ≤ (boundary G U S).card) :
    connected G U d := by sorry

end HighConnectivityChallenge
