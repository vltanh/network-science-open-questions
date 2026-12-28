module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Connected switches and the classes of the flip chain

The comparison includes the leaf allocation for two trees, the
alternating trail support estimate, the extraction and rigidity
of split factors, record decoding, reversal and path comparison.
The graph constructions and mixing time deductions use these results
in the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves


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

/-- Adjacent transpositions inside a path, with permissions at the ends. -/
inductive Moves {V : Type} (left right : V → Prop) : List V → List V → Prop where
  | stay (l) : Moves left right l l
  | join {a b c} : Moves left right a b → Moves left right b c → Moves left right a c
  | exchange (s : List V) (x y : V) (t : List V) :
      (s ≠ [] ∨ left y) → (t ≠ [] ∨ right x) →
      Moves left right (s ++ x :: y :: t) (s ++ y :: x :: t)

/-- A list of addresses covering every unequal entry. -/
def Close {V : Type} (r : ℕ) (A B : V → V → Bool) :=
  ∃ a : Fin r → V × V, ∀ x y, A x y ≠ B x y → (x,y) ∈ Set.range a

/-- Neighbors in a prescribed set. -/
def row {V : Type} (E : V → V → Prop) (Z : Finset V) (x : V) :=
  Z.filter (fun z => E x z)

/-- An initial split factor with clique A and independent set B. -/
def Factor {V : Type} (E : V → V → Prop) (A B : Finset V) : Prop :=
  A.Nonempty ∧ Disjoint A B ∧
  (∀ x ∈ A, ∀ y, y ∉ B → x ≠ y → E x y) ∧
  (∀ x ∈ B, ∀ y, E x y → y ∈ A)

/-- Total counting energy on a directed list. -/
def cost {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

/-- Number of uses of a directed move, including its position on a route. -/
def uses {I J : Type} [Fintype I] {k : ℕ} (w : I → Fin k → J) (j : J) :=
  (univ.filter (fun a : I × Fin k => w a.1 a.2 = j)).card

end ConnectedMoves

open ConnectedMoves

namespace ConnectedMovesChallenge

theorem cancel {I : Type} [Fintype I] (a b : I → ℕ) (p : I ≃ I) (u : I)
    (h : ∀ i, i ≠ u → a i = b i) (hp : ∀ i, a i = b (p i)) :
    a u = b u := by sorry

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by sorry

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by sorry

theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by sorry

theorem codes {I V T : Type} [Fintype I] [Fintype V] [Fintype T] (r : ℕ)
    (X : I → V → V → Bool) (Y : V → V → Bool) (tag : I → T)
    (h : ∀ i, Close r (X i) Y)
    (hin : ∀ i j, X i = X j → tag i = tag j → i = j) :
    Fintype.card I ≤ (Fintype.card V * Fintype.card V)^r * 2^r * Fintype.card T := by sorry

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

theorem allocate {V : Type} [Fintype V] (b : V → ℤ) (P Q : Finset V)
    (hp : P.card ≤ 2) (hq : Q.card ≤ 2) (hd : Disjoint P Q)
    (hb : ∀ x, b x ≤ 1) (ht : ∑ x, b x = 4) :
    ∃ S : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      ∑ x ∈ S, b x = 2 ∧ ∑ x ∈ Sᶜ, b x = 2 := by sorry

theorem support {V : Type} (E : V → V → Prop) (U R : Finset V) (r : ℕ)
    (hR : R.card ≤ 8*r)
    (hd : ∑ x ∈ U, (row E U x).card ≤ 2*U.card + 2*r)
    (hs : ∀ x ∈ U, x ∉ R →
      ∃ (S : Finset V) (z : V), S ⊆ U ∧ 5 ≤ S.card ∧
        ∀ y ∈ S, x ≠ y → z ≠ y → E x y) :
    U.card ≤ 26*r := by sorry

theorem split {V : Type} (E : V → V → Prop) (Z B : Finset V)
    (he : ∀ x y, E x y → E y x)
    (hz : Z.Nonempty) (hd : Disjoint Z B)
    (hc : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → E x y)
    (hf : ∀ x, x ∉ Z → x ∉ B → row E Z x = Z)
    (hp : ∀ x ∈ B, (row E Z x).Nonempty ∧ row E Z x ≠ Z)
    (hsub : ∀ x ∈ B, ∀ y, y ∉ Z → E x y → row E Z y ⊆ row E Z x)
    (hcomp : ∀ x ∈ B, (∃ y ∈ B, E x y) → ∀ w ∈ B,
      row E Z x ⊆ row E Z w ∨ row E Z w ⊆ row E Z x) :
    ∃ A L : Finset V, A ⊆ Z ∧ L ⊆ B ∧ Factor E A L := by sorry

theorem forced {V : Type} [Fintype V] (X Y : V → V → ℤ) (p : V → ℤ)
    (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hd : ∀ i, ∑ j, X i j = ∑ j, Y i j)
    (hs : ∀ i j, 0 ≤ (p i + p j)*(X i j - Y i j)) :
    ∀ i j, p i + p j ≠ 0 → X i j = Y i j := by sorry

end ConnectedMovesChallenge
