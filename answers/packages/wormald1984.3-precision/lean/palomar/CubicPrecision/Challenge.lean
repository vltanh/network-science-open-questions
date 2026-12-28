module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Explicit precision in RANCUBIC

The binary word law and normalized type counts give a pointwise bound for any
finite event of admissible transcripts.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

/-- Type counts for C, divided by the common row scale. -/
structure Row where
  one : ℚ
  two : ℚ
  three : ℚ
  four : ℚ
  five : ℚ

def Row.c (r : Row) : ℚ := r.one + r.two + r.three + r.four + r.five

def Row.b (r : Row) : ℚ := r.c + r.five + r.two

/-- A term and its row total, in the same units. -/
def Row.pair (r : Row) (x y : ℚ) : Prop :=
  (y = r.c ∧ (x = r.one ∨ x = r.two ∨ x = r.three ∨ x = r.four ∨ x = r.five)) ∨
  (y = r.b ∧ (x = r.c ∨ x = r.five ∨ x = r.two))

/-- At order four the scale is 12. At order j ≥ 6 it is j(j−1)(j−2) b_{j−2}. -/
def initial : Row := ⟨0, 0, 1, 0, 0⟩

def advance (j : ℚ) (p s : Row) : Row :=
  let v := if j = 6 then 0 else 1 / (2 * (j-2) * (j-4) * p.b)
  ⟨(3*j-8) / (4*(j-2)), 1 / (j-2), v * (s.c / s.b) / (3*(j-4)),
    if j < 10 then 0 else v / (2*(j-6)*s.b), v⟩

/-- Current and preceding rows at order 4+2i. -/
def rows : ℕ → Row × Row
  | 0 => (initial, initial)
  | i+1 => (advance (6 + 2*(i:ℚ)) (rows i).1 (rows i).2, (rows i).1)

/-- A binary exponent and F significant bits. -/
def unitAt (F : ℕ) (x : ℚ) : ℚ := 2 ^ (Int.log 2 x) / 2 ^ (F-1)

def chop (F : ℕ) (x : ℚ) : ℚ := (⌊x / unitAt F x⌋₊ : ℚ) * unitAt F x

/-- A nonnegative linear computation. A scaling is one prescribed multiplication or division. -/
inductive Expr
  | lit (n : ℕ)
  | scale (a : ℚ) (ha : 0 ≤ a) (x : Expr)
  | add (x y : Expr)

def Expr.eval (f : ℚ → ℚ) : Expr → ℚ
  | .lit n => f n
  | .scale a _ x => f (a * x.eval f)
  | .add x y => f (x.eval f + y.eval f)

def Expr.depth : Expr → ℕ
  | .lit _ => 1
  | .scale _ _ x => x.depth + 1
  | .add x y => max x.depth y.depth + 1

/-- The selected term follows a partial sum. Remaining terms complete the total. -/
structure Draw where
  left : Expr
  item : Expr
  rest : List Expr

def Draw.right (d : Draw) := Expr.add d.left d.item

def Draw.total (d : Draw) := d.rest.foldl Expr.add d.right

def Draw.prob (d : Draw) := d.item.eval id / d.total.eval id

/-- Count the random words whose truncated scaled products lie below a threshold. -/
def ticks (F : ℕ) (y a : ℚ) : ℕ :=
  #((range (2^F)).filter (fun t : ℕ => chop F (y * t / 2^F) < a))

def Draw.sample (F : ℕ) (d : Draw) : ℚ :=
  let y := d.total.eval (chop F)
  ((ticks F y (d.right.eval (chop F)) : ℚ) - ticks F y (d.left.eval (chop F))) / 2^F

/-- A label or edge choice, or a positive term in a scaled B or C row. -/
def Draw.admits (n : ℕ) (d : Draw) : Prop :=
  d.total.depth ≤ 16*n ∧
  ((d.item.eval id = 1 ∧ d.total.eval id ≤ 2*(n:ℚ)) ∨
    ∃ i : ℕ, 4 + 2*i ≤ n ∧ ∃ k x y : ℚ, 0 < k ∧ 0 < x ∧ (rows i).1.pair x y ∧
      d.item.eval id = k*x ∧ d.total.eval id = k*y)

def traceOK (n : ℕ) (l : List Draw) : Prop :=
  l.length ≤ 3*n ∧ ∀ d ∈ l, d.admits n

def mass (p : Draw → ℚ) (l : List Draw) : ℚ := (l.map p).prod

/-- The error request is capped at one before allocating bits. -/
def precision (n : ℕ) (ε : ℚ) : ℕ :=
  10 + (Int.clog 2 (1 / min 1 ε)).toNat + 4 * Nat.clog 2 n

end CubicPrecision

open CubicPrecision

namespace CubicPrecisionChallenge

theorem fraction {i : ℕ} {x y : ℚ} (hp : (rows i).1.pair x y) (hx : 0 < x) :
    y ≤ 48 * (4 + 2*(i:ℚ))^3 * x := by sorry

theorem chopping {F : ℕ} (hF : 1 ≤ F) {x : ℚ} (hx : 0 ≤ x) :
    (1 - 2 / (2:ℚ)^F)*x ≤ chop F x ∧ chop F x ≤ x ∧ chop F (chop F x) = chop F x := by sorry

theorem evaluation {F : ℕ} (hF : 1 ≤ F) (a : Expr) :
    (1 - 2 / (2:ℚ)^F * (a.depth:ℚ))*a.eval id ≤ a.eval (chop F) ∧
    a.eval (chop F) ≤ a.eval id := by sorry

theorem threshold {F : ℕ} {y a : ℚ} (hF : 1 ≤ F) (hy : 0 < y) (ha : 0 ≤ a)
    (hay : a ≤ y) (h : chop F a = a) :
    ticks F y a = ⌈(2:ℚ)^F * a / y⌉₊ := by sorry

theorem emptyTerm {F : ℕ} (hF : 1 ≤ F) (d : Draw) (h : d.item.eval id = 0) :
    d.sample F = 0 := by sorry

theorem localError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {d : Draw} (hd : d.admits n) :
    let δ := 160*(n:ℚ)^3 / 2^F
    (1-δ)*d.prob ≤ d.sample F ∧ d.sample F ≤ (1+δ)*d.prob := by sorry

theorem eventError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {α : Type} (s : Finset α) (paths : α → List Draw) (h : ∀ t ∈ s, traceOK n (paths t)) :
    let e := 960*(n:ℚ)^4 / 2^F
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-e)*p ≤ q ∧ q ≤ (1+e)*p := by sorry

theorem sufficient {F n : ℕ} {ε : ℚ} (hn : 4 ≤ n) (he : 0 < ε)
    (hF : precision n ε ≤ F) {α : Type} (s : Finset α) (paths : α → List Draw)
    (h : ∀ t ∈ s, traceOK n (paths t)) :
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-ε)*p ≤ q ∧ q ≤ (1+ε)*p := by sorry

end CubicPrecisionChallenge
