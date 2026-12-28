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
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Local flips for regular graphs of either parity

The formal claims cover the record rule, edit and reserve estimates,
path orders, counting from bounded support, and transfer of a counting
Poincaré inequality. Graph applications and mixing are manuscript proofs.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OddFlips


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

/-- Matrices agreeing except on a square indexed by at most r vertices. -/
def Close {V : Type} (r : ℕ) (A B : V → V → Bool) :=
  ∃ a : Fin r → V, ∀ x y, A x y ≠ B x y → x ∈ Set.range a ∧ y ∈ Set.range a

/-- Total counting energy on a directed list. -/
def cost {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

/-- Number of uses of a directed move, including its position on a route. -/
def uses {I J : Type} [Fintype I] {k : ℕ} (w : I → Fin k → J) (j : J) :=
  (univ.filter (fun a : I × Fin k => w a.1 a.2 = j)).card

end OddFlips

open OddFlips

namespace OddFlipsChallenge

theorem cancel {I : Type} [Fintype I] (a b : I → ℕ) (p : I ≃ I) (u : I)
    (h : ∀ i, i ≠ u → a i = b i) (hp : ∀ i, a i = b (p i)) :
    a u = b u := by sorry

theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by sorry

theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by sorry

theorem dense (d m b : ℤ) (hd : 100 ≤ d) (hm : d-18 ≤ m)
    (he : (d-19)*m ≤ 2*(b+m-1+20*d)) : 20 ≤ b := by sorry

theorem sparse (d n m b : ℤ) (hd : 3 ≤ d) (hu : d < 100)
    (hn : 6000000 ≤ n) (hm : n ≤ 11*m)
    (he : d*m ≤ 2*(b+m-1+20*(d+1)*d)+20) :
    10*(2*d) ≤ b := by sorry

theorem reserve {I : Type} (s : Finset I) (r k : ℕ) (bad : I → Finset I)
    (hr : 0 < r) (hb : ∀ i, (bad i).card ≤ r)
    (hi : ∀ i, i ∈ bad i) (hs : ∀ i j, i ∈ bad j → j ∈ bad i)
    (hc : k*r ≤ s.card) :
    ∃ t : Finset I, t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ bad i := by sorry

theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by sorry

theorem detour {V : Type} (A B F : Finset V) (h : A.card = B.card)
    (hs : ((B \ A) ∩ F).card < (A \ B).card) :
    ∃ z ∈ B, z ∉ A ∧ z ∉ F := by sorry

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

end OddFlipsChallenge
