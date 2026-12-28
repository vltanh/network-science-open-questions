module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Connected switches on regular digraphs

The claims concern the successor obstruction, connectivity via a pivot,
record decoding, auxiliary arcs, common neighbours and saturation, and
counting comparison. The graph routes and mixing bounds are manuscript proofs.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedFlips


/-- Exchange the successors of a pair of vertices. -/
def exchange {V : Type} (f : V → V) (a b t : V) : V :=
  if t = a then f b else if t = b then f a else f t

/-- Weak connectivity in terms of cuts. -/
def Connected {V : Type} (G : V → V → Prop) : Prop :=
  ∀ side : V → Bool, (∀ i j, G i j → side i = side j) → ∀ i j, side i = side j

/-- Predecessors of a vertex, from a finite set of successors at each vertex. -/
def column {V : Type} [Fintype V] (A : V → Finset V) (x : V) : Finset V :=
  univ.filter fun i => x ∈ A i

/-- The component entries are the strict records in order along the cut chain. -/
def records (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => if m < a then a :: records a l else records m l

/-- Each segment starts with the largest marked label on it. -/
def segments (m : ℕ) : List (ℕ × List ℕ) → Prop
  | [] => True
  | (a,t) :: l => m < a ∧ (∀ b ∈ t, b ≤ a) ∧ segments a l

/-- Consecutive ordered links, including the link from the initial label. -/
def arrows {V : Type} (x : V) : List V → Finset (V × V)
  | [] => ∅
  | y :: l => insert (x,y) (arrows y l)

/-- Matrices agreeing except on a square indexed by at most r vertices. -/
def Close {V : Type} (r : ℕ) (A B : V → V → Bool) :=
  ∃ a : Fin r → V, ∀ x y, A x y ≠ B x y → x ∈ Set.range a ∧ y ∈ Set.range a

/-- Total counting energy on a directed list. -/
def cost {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

/-- Number of uses of a directed move, including its position on a route. -/
def uses {I J : Type} [Fintype I] {k : ℕ} (w : I → Fin k → J) (j : J) :=
  (univ.filter (fun a : I × Fin k => w a.1 a.2 = j)).card

end DirectedFlips

open DirectedFlips

namespace DirectedFlipsChallenge

theorem obstruction {V : Type} (f : V → V) (a b : V) (h : a ≠ b)
    (hr : ∃ i : ℕ, f^[i] b = a) :
    ¬ ∃ j : ℕ, (exchange f a b)^[j] a = b := by sorry

theorem localConnected {V : Type} (G H : V → V → Prop) (b c x y : V)
    (hg : Connected G) (hp : H b c ∨ H c b)
    (hb : H b y) (hc : H c x)
    (hk : ∀ i j, G i j → H i j ∨ (i = b ∧ j = x) ∨ (i = c ∧ j = y)) :
    Connected H := by sorry

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by sorry

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by sorry

theorem reserve (d m r : ℤ) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (he : d*m ≤ 1+(m-1)+2*(d-1)+r) : 0 < r := by sorry

theorem common {V : Type} [Fintype V] [DecidableEq V] (B C : Finset V)
    (b c : V) (hbc : b ≠ c) (hb : b ∉ B ∪ C) (hc : c ∉ B ∪ C)
    (hd : Fintype.card V ≤ B.card + C.card + 1) :
    (B ∩ C).Nonempty := by sorry

theorem outside {V : Type} [DecidableEq V] (B Z : Finset V) (z x b : V)
    (he : B.card = Z.card) (hz : z ∈ B) (hx : x ∈ B) (h : z ≠ x)
    (nz : z ∉ Z) (nx : x ∉ Z) :
    ∃ t ∈ Z, t ∉ B ∧ t ≠ b := by sorry

theorem saturation {V : Type} [Fintype V] [DecidableEq V] (A : V → Finset V)
    (d : ℕ) (b c x : V) (hbc : b ≠ c) (hb : b ∉ A b) (hc : c ∉ A c)
    (hx : x ∈ A b) (hn : x ∉ A c) (hxc : x ≠ c)
    (hr : ∀ i, (A i).card = d) (hi : ∀ t, (column A t).card = d)
    (hne : (A b ∩ A c).Nonempty)
    (hs : ∀ z ∈ A b ∩ A c, (A b ∪ A c).erase z ⊆ A z) :
    (A b ∩ A c).card + 1 = d ∧ ∀ t ∈ A x, t ∉ A b ∪ A c := by sorry

theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ Fintype.card V ^ r * 2^(r*r) * Fintype.card T := by sorry

theorem route {I J : Type} [Fintype I] [Fintype J] (k B : ℕ)
    (w : I → Fin k → J) (x : I → ℝ) (z : J → ℝ)
    (ht : ∀ i, x i = ∑ a, z (w i a))
    (hb : ∀ j, z j ≠ 0 → uses w j ≤ B) :
    cost x ≤ (k:ℝ)*B * cost z := by sorry

theorem transfer {S X I J : Type} [Fintype S] [Fintype X] [Fintype I] [Fintype J]
    (h : S → X) (ι : X → S) (a b : I → S) (u v : J → X)
    (k B : ℕ) (w : I → Fin k → J) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ x, h (ι x) = x)
    (hp : ∀ g : S → ℝ, ∃ c, cost (fun i => g i - c) ≤
       t * cost (fun i => g (a i) - g (b i)))
    (hf : ∀ f : X → ℝ, ∀ i, f (h (a i)) - f (h (b i)) =
       ∑ j, (f (u (w i j)) - f (v (w i j))))
    (hb : ∀ j, u j ≠ v j → uses w j ≤ B)
    (f : X → ℝ) (hz : ∑ x, f x = 0) :
    cost f ≤ t * ((k:ℝ)*B) * cost (fun j => f (u j) - f (v j)) := by sorry

end DirectedFlipsChallenge
