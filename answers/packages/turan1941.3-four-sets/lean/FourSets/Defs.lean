module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
namespace FourSets

abbrev Pts := Finset ℕ
abbrev Fam := Finset Pts

def Uniform (V : Pts) (E : Fam) : Prop :=
  ∀ f ∈ E, f ⊆ V ∧ #f = 4

def Turan (V : Pts) (E : Fam) (k : ℕ) : Prop :=
  ∀ W ⊆ V, #W = k → ∃ f ∈ E, f ⊆ W

def Meets (T A : Pts) : Prop := ∃ x ∈ T, x ∈ A

def Covers (T : Pts) (E : Fam) : Prop :=
  ∀ f ∈ E, Meets T f

def Large (E : Fam) (t : ℕ) : Prop :=
  ∀ T, Covers T E → t ≤ #T

def star (E : Fam) (x : ℕ) : Fam := E.filter (x ∈ ·)

def Subcubic (V : Pts) (E : Fam) : Prop :=
  ∀ x ∈ V, #(star E x) ≤ 3

/-- No other edge of E meets the subfamily on W. -/
def Piece (V : Pts) (E : Fam) (W : Pts) (G : Fam) : Prop :=
  W ⊆ V ∧ G ⊆ E ∧ ∀ f ∈ E, f ∈ G ∨ Disjoint f W

/-- The pairs of a generalized triangle. -/
structure Tri where
  p : Pts
  q : Pts
  r : Pts
  hp : #p = 2
  hq : #q = 2
  hr : #r = 2
  pq : Disjoint p q
  pr : Disjoint p r
  qr : Disjoint q r

def Tri.base (C : Tri) : Pts := C.p ∪ C.q ∪ C.r

def Tri.edges (C : Tri) : Fam :=
  {C.p ∪ C.q, C.p ∪ C.r, C.q ∪ C.r}

/-- Disjoint single edges and triangles. The indices count the single
edges and the number of vertices in a minimum transversal, respectively. -/
inductive Tiles : Pts → Fam → ℕ → ℕ → Prop
  | nil : Tiles ∅ ∅ 0 0
  | block {V E b t} (A : Pts) (hc : #A = 4) (hs : Disjoint A V)
      (h : Tiles V E b t) : Tiles (A ∪ V) (insert A E) (b+1) (t+1)
  | triangle {V E b t} (C : Tri) (hs : Disjoint C.base V)
      (h : Tiles V E b t) : Tiles (C.base ∪ V) (C.edges ∪ E) b (t+2)

/-- Chvátal and McDiarmid, Combinatorica 12 (1992), for four-sets. -/
def ChvatalMcDiarmid : Prop :=
  ∀ V E, Uniform V E → ∃ T, Covers T E ∧ 6 * #T ≤ #V + 2 * #E

/-- Henning and Löwenstein, Theorem 2.1(b), applied to the components. -/
def HenningLowenstein : Prop :=
  ∀ V E, Uniform V E →
    (∃ T, Covers T E ∧ 6 * #T = #V + 2 * #E) →
    (∀ T, Covers T E → #V + 2 * #E ≤ 6 * #T) →
    ∃ b t, Tiles V E b t

def triples (E : Fam) : Fam := E.filter (fun f => #f = 3)

def shrink (E : Fam) (x : ℕ) : Fam := E.image (fun f => f.erase x)

/-- Henning and Yeo, Theorem 3, for sizes three and four with at most
two triples. A possible bad component is a triangle shrunk at one point.
The label z can be any label outside the ground set. -/
def HenningYeo : Prop :=
  ∀ V E, (∀ f ∈ E, f ⊆ V ∧ (#f = 3 ∨ #f = 4)) →
    Subcubic V E → #(triples E) ≤ 2 →
    (∃ T, Covers T E ∧ 12 * #T ≤ 3 * #V + 2 * #E + #(triples E)) ∨
    ∀ z : ℕ, z ∉ V → ∃ C : Tri, z ∈ C.r ∧
      Piece V E (C.base.erase z) (shrink C.edges z)

/-- The minimum in the family singled out by Sidorenko. -/
def Exact (m : ℕ) (V : Pts) : Prop :=
  (∃ E, Uniform V E ∧ Turan V E (4*m+3) ∧ #E = 7*m+3) ∧
  ∀ E, Uniform V E → Turan V E (4*m+3) → 7*m+3 ≤ #E

end FourSets
