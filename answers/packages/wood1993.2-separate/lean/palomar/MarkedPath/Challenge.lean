module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace MarkedPath

variable {V : Type}

structure Core (V : Type) where
  arc : V → V → Prop
  a : V
  d : V
  z : V
  x : V
  ad : a ≠ d
  az : a ≠ z
  ax : a ≠ x
  dz : d ≠ z
  dx : d ≠ x
  zx : z ≠ x
  loopless : ∀ y, ¬arc y y
  out : ∀ y, arc z y ↔ y = x

def Steps {A : Type} (r : A → A → Prop) : A → List A → A → Prop
  | i, [], w => i = w
  | i, j :: l, w => r i j ∧ Steps r j l w

def Through (H : Core V) : Prop :=
  ∃ l, Steps H.arc H.a l H.d ∧ (H.a :: l).Nodup ∧ H.z ∈ l

inductive Node (V : Type)
  | S | T | U | W | K | O (i : V)
  deriving Fintype

open Node

abbrev Edge (V : Type) := Node V × Node V

def aug (H : Core V) (i j : V) :=
  H.arc i j ∨ (i ≠ H.a ∧ i ≠ H.z ∧ j = H.a) ∨ (i = H.a ∧ j = H.d)

def link (H : Core V) : Node V → Node V → Prop
  | S, U | S, K | K, U | U, W | U, T | W, T => True
  | S, O j => j = H.z
  | U, O j => j = H.a
  | O i, T => i = H.d
  | O i, O j => aug H i j
  | _, _ => False

def marks (H : Core V) : Finset (Edge V) :=
  {(S,U),(S,K),(O H.z,O H.x)}

def exits (H : Core V) : Finset (Edge V) :=
  {(U,T),(W,T),(O H.d,T)}

structure Point (V : Type) where
  a : Node V → ℝ
  b : Edge V → ℝ
  g : Edge V → ℝ

def test (H : Core V) : Point V where
  a i := if i = S ∨ i = O H.z then 0 else if i = T then 1 else 1/3
  b e := if e ∈ marks H then 1/3 else 0
  g e := if e ∈ exits H then 2/3 else 0

def box (q : ℝ) := 0 ≤ q ∧ q ≤ 1

structure Feasible [Fintype V] (H : Core V) (p : Point V) : Prop where
  pot : ∀ i, box (p.a i)
  cost : ∀ e, box (p.b e)
  spend : ∀ e, box (p.g e)
  src : p.a S = 0
  snk : p.a T = 1
  row : ∀ i j, link H i j → p.a j - p.a i ≤ p.b (i,j) + p.g (i,j)
  off : ∀ i j, ¬link H i j → p.b (i,j) = 0 ∧ p.g (i,j) = 0
  budget : ∑ e, p.g e ≤ 2

def Mid (p q w : Point V) :=
  (∀ i, p.a i + q.a i = 2*w.a i) ∧ (∀ e, p.b e + q.b e = 2*w.b e) ∧
  (∀ e, p.g e + q.g e = 2*w.g e)

def used : Node V → List (Node V) → Finset (Edge V)
  | _, [] => ∅
  | i, j :: l => insert (i,j) (used j l)

abbrev Family (V : Type) := Finset (List (Node V))

def pack (H : Core V) (i : Node V) (F : Family V) :=
  (∀ l ∈ F, Steps (link H) i l T ∧ (i :: l).Nodup) ∧
  ∀ l ∈ F, ∀ r ∈ F, l ≠ r → Disjoint (used i l) (used i r)

def price (H : Core V) (i : Node V) (F : Family V) :=
  ∑ e ∈ F.biUnion (used i), (test H).b e

def hit (H : Core V) (i : Node V) (F : Family V) (maximum : Bool) :=
  i ≠ T ∧ pack H i F ∧ 2 < F.card ∧
  (maximum = true → ∀ G, pack H i G → G.card ≤ F.card) ∧
  0 < price H i F ∧ price H i F < (F.card - (2:ℝ)) * (1 - (test H).a i)

end MarkedPath
-- END SHARED DEFINITIONS

open MarkedPath
open scoped Classical

namespace MarkedPathChallenge
open Node

theorem admissible (V : Type) [Fintype V] (H : Core V) :
    Feasible H (test H) ∧ (∑ e, (test H).b e) = 1 ∧ (test H).a U = 1/3 := by sorry

theorem minimum (V : Type) [Fintype V] (H : Core V) (p : Point V) (h : Feasible H p) :
    1 ≤ ∑ e, p.b e := by sorry

theorem extreme (V : Type) [Fintype V] (H : Core V) (p q : Point V)
    (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H)) : p = test H := by sorry

theorem source (V : Type) (H : Core V) (i : Node V) (F : Family V) (m : Bool)
    (h : hit H i F m) : i = U ∧ F.card = 3 := by sorry

theorem extract (V : Type) (H : Core V) :
    (∃ l, Steps (link H) U l T ∧ (U :: l).Nodup ∧
      ∃ e ∈ used U l, e ∈ marks H) ↔ Through H := by sorry

theorem assemble (V : Type) (H : Core V) (m : Bool) :
    (∃ F, pack H U F ∧ F.card = 3 ∧ price H U F = 0) ∧
    (Through H → ∃ F, hit H U F m) := by sorry

theorem reduction (V : Type) (H : Core V) (m : Bool) :
    (∃ i F, hit H i F m) ↔ Through H := by sorry

end MarkedPathChallenge
