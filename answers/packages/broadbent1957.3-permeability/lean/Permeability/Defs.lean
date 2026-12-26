module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Finset Relation

namespace Permeability

variable {V : Type*}

def addRoutes (R H : V → V → Prop) (x y : V) := R x y ∨ H x y

inductive Reaches (R : V → V → Prop) (x : V) : ℕ → V → Prop
  | here : Reaches R x 0 x
  | step {k u v} : Reaches R x k u → R u v → Reaches R x (k+1) v

def Hits (R : V → V → Prop) (x : V) (r : V → ℕ) (n : ℕ) : Prop :=
  ∃ y, ReflTransGen R x y ∧ r y = n

def Wet (R : V → V → Prop) (x : V) := {y | ReflTransGen R x y}

def MetricFrom (R : V → V → Prop) (x : V) (r : V → ℕ) : Prop :=
  r x = 0 ∧ (∀ u v, R u v → r v ≤ r u + 1) ∧ ∀ y, Reaches R x (r y) y

/-- A change is confined to the farthest layer of a cell.
A cell containing the observer off its base is left untouched. -/
structure Fringe (x : V) (root : V → V) (r : V → ℕ)
    (R H : V → V → Prop) : Prop where
  crossing : ∀ u v, R u v → root u ≠ root v → u = root u ∧ v = root v
  local_edge : ∀ u v, H u v → root u = root v
  external : ∀ u v, H u v → root x ≠ root u ∨ x = root x
  terminal : ∀ u v, H u v → ∀ t, root t = root u → r t ≤ r u

/-- Values on integer levels of a tree oriented towards an end. -/
abbrev Pattern := ℤ → Bool

def bit (s : Pattern) (i : ℤ) : ℤ := if s i then 1 else 0

def shell (s : Pattern) (k : ℕ) : ℤ :=
  if k = 0 then bit s 0 else
    2^k * bit s k + bit s (-(k : ℤ)) +
      ∑ j ∈ range k, (2 : ℤ)^(k-1-j) * bit s (k-1-2*(j : ℤ))

def Agrees (s t : Pattern) (k : ℕ) : Prop :=
  ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ k → s i = t i

/-- Walk counts indexed from the earliest coefficient on which the decorations differ. -/
def response (B F : ℕ → ℤ) (s : Pattern) (n : ℕ) :=
  B n + ∑ k ∈ range (n/2+1), shell s k * F (n-2*k)

/-- A binary pendant tree of depth three, with a terminal cycle. -/
def cellEdges (b : Bool) : List (ℕ × ℕ) :=
  [(0,1),(1,2),(1,3),(2,4),(2,5),(3,6),(3,7)] ++
    if b then [(4,5),(5,6),(6,7),(7,4)] else [(4,6),(6,5),(5,7),(7,4)]

def next (b : Bool) (u : ℕ) :=
  (cellEdges b).filterMap fun (x,y) ↦
    if x = u then some y else if y = u then some x else none

/-- Count walks by extending to a neighbor outside the visited list. -/
def paths (b : Bool) (u : ℕ) (seen : List ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (((next b u).filter (fun v ↦ v ∉ seen)).map
      fun v ↦ paths b v (v :: seen) n).sum

def cellCount (b : Bool) (n : ℕ) := paths b 0 [0] n

/-- Failure of all bonds in a finite set when q is the closure probability. -/
def dry {E : Type*} (q : ℝ) (A : Finset E) := q^A.card


/-- Sum of the normalized likelihood scores against adjoining hypotheses. -/
noncomputable def total {I Ω : Type*} [Fintype I] (W : I → Ω → ℝ) (y : Ω) :=
  ∑ i, W i y

/-- A finite experiment with common rules for choosing the next observation.
The state can record the entire history. -/
noncomputable def moment {X Ω : Type*} [Fintype Ω] (k : X → Ω → ℝ)
    (nextState : X → Ω → X) (f : X → Ω → ℝ) : ℕ → X → ℝ
  | 0, _ => 1
  | t+1, x => ∑ y, k x y * f x y * moment k nextState f t (nextState x y)

/-- Figure 5 of Aliste-Prieto, Crew, Spirkl and Zamora, with labels
shifted down by one. The switch edge has endpoints 5 and 6. -/
def panel (b : Bool) (i : Fin 12) : Fin 8 × Fin 8 :=
  let k : Fin 8 := if b then 5 else 6
  match i.val with
  | 0 => (0,1) | 1 => (1,2) | 2 => (2,3) | 3 => (3,4)
  | 4 => (3,7) | 5 => (4,7) | 6 => (1,5) | 7 => (2,5)
  | 8 => (2,6) | 9 => (4,6) | 10 => (0,k) | _ => (3,k)

def rotate (g : Bool) (v : Fin 8) : Fin 8 :=
  if g then v else
    match v.val with
    | 0 => 6 | 1 => 4 | 2 => 3 | 3 => 5
    | 4 => 1 | 5 => 7 | 6 => 2 | _ => 0

def reorder (g : Bool) (i : Fin 12) : Fin 12 :=
  if g then i else
    match i.val with
    | 0 => 9 | 1 => 3 | 2 => 11 | 3 => 6
    | 4 => 10 | 5 => 0 | 6 => 5 | 7 => 4
    | 8 => 2 | 9 => 1 | 10 => 8 | _ => 7

def collapse (g : Bool) (v : Fin 8) : Fin 8 :=
  if g && v == 6 then 5 else v

def pairImage (f : Fin 8 → Fin 8) (e : Fin 8 × Fin 8) :=
  (min (f e.1) (f e.2), max (f e.1) (f e.2))

/-- Positions range from 0 to 7. The value 8 starts an empty word. -/
def panelAdj (b : Bool) (x y : ℕ) : Bool :=
  if x < 8 then
    let a := min x y
    let c := max x y
    (a == 5 && c == 6) ||
      (List.finRange 12).any fun i ↦
        (panel b i).1.val == a && (panel b i).2.val == c
  else false

def radix : ℕ := 2^24

/-- Appending an unused vertex starts a run or continues it over a bond.
A word with h letters in j runs contributes radix^(9h+j). -/
def packings (b : Bool) (last used : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + radix^9 * ((List.range 8).map fun v ↦
      if used.testBit v then 0 else
        (radix + (if panelAdj b last v then 1 else 0)) *
        (match used ||| 2^v with
        | 0 => 0
        | m+1 => packings b v (m+1) k)).sum

def panelCode (b : Bool) := packings b 8 0 8

end Permeability
