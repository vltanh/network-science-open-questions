module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Checkerboards

open Finset

abbrev Board (m n : ℕ) := Fin m → Fin n → Bool

variable {m n : ℕ}

/-- One side of a balanced complete bipartite graph has size floor(t/2). -/
def halfProduct (t : ℕ) := (t / 2) * (t - t / 2)

def allCells (m n : ℕ) : Board m n := fun _ _ ↦ true

def offDiag (n : ℕ) : Board n n := fun i j ↦ decide (i ≠ j)

def common (G : Board m n) (i j : Fin m) :=
  univ.filter fun c ↦ G i c = true ∧ G j c = true

/-- Columns displaying (1,0) on a row pair in the allowed cells. -/
def forward (G M : Board m n) (i j : Fin m) :=
  ((common G i j).filter fun c ↦ M i c = true ∧ M j c = false).card

def differences (G M : Board m n) (i j : Fin m) :=
  forward G M i j + forward G M j i

def weight (G M : Board m n) (i j : Fin m) :=
  forward G M i j * forward G M j i

def pairs (f : Fin m → Fin m → ℕ) :=
  ∑ i, ∑ j, if i < j then f i j else 0

/-- One column of each orientation gives one switch on the unordered row pair. -/
def count (G M : Board m n) := pairs (weight G M)

/-- Ordered pairs of allowed rows showing (1,0), summed over columns. -/
def margin (G M : Board m n) :=
  ∑ c, (univ.filter fun i ↦ G i c = true ∧ M i c = true).card *
       (univ.filter fun i ↦ G i c = true ∧ M i c = false).card

def defect (G M : Board m n) (q : ℕ) :=
  pairs fun i j ↦ differences G M i j * (q - differences G M i j)

def mixed (G M : Board m n) (q : ℕ) (i j : Fin m) : Prop :=
  0 < differences G M i j ∧ differences G M i j < q

/-- A row split with agreement within each part and optimal complementary pairs across it. -/
def Split (G M : Board m n) (q : ℕ) : Prop :=
  ∃ r : Fin m → Bool,
    (univ.filter fun i ↦ r i = true).card *
    (univ.filter fun i ↦ r i = false).card = halfProduct m ∧
    ∀ i j, (∀ c ∈ common G i j, M i c = M j c ↔ r i = r j) ∧
      (r i ≠ r j → weight G M i j = halfProduct q)

def blocks (m n : ℕ) : Board m n :=
  fun i j ↦ decide (i.val < m / 2) ^^ decide (j.val < n / 2)

def edits (M : Board m n) (r : Fin m → Bool) (c : Fin n → Bool) :=
  ∑ i, (univ.filter fun j ↦ M i j ≠ (r i ^^ c j)).card

end Checkerboards

open Checkerboards
namespace CheckerboardsChallenge

variable {m n q : ℕ} {G M : Board m n}

/-- The balanced product equals the sharp integer quadratic bound. -/
theorem floor_formula (t : ℕ) : halfProduct t = t^2 / 4 := by sorry

/-- A quantitative upper bound with arbitrary forbidden cells and actual column margins. -/
theorem masked (h : ∀ i j, i ≠ j → (common G i j).card ≤ q) :
    4*q*count G M + (q-1)*defect G M q ≤ 4*halfProduct q*margin G M := by sorry

/-- The rectangular maximum from Moon and Moser's bipartite tournament theorem. -/
theorem rectangle (M : Board m n) :
    count (allCells m n) M ≤ halfProduct m * halfProduct n := by sorry

theorem rectangle_attained (m n : ℕ) :
    count (allCells m n) (blocks m n) = halfProduct m * halfProduct n := by sorry

theorem rectangle_equality (M : Board m n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    count (allCells m n) M = halfProduct m * halfProduct n ↔
      Split (allCells m n) M n := by sorry

/-- Entry edits to a matrix with two complementary row types. -/
theorem stability (M : Board m n) (hm : 0 < m) (hn : 2 ≤ n) :
    ∃ r c, m*(n-1)*edits M r c ≤
      16*(halfProduct m * halfProduct n - count (allCells m n) M) := by sorry

/-- Exact maximum for rectangles avoiding a forbidden diagonal. -/
theorem loopless (M : Board n n) (hn : 4 ≤ n) :
    count (offDiag n) M ≤ halfProduct n * halfProduct (n-2) := by sorry

theorem loopless_attained (n : ℕ) (hn : 4 ≤ n) :
    count (offDiag n) (blocks n n) = halfProduct n * halfProduct (n-2) := by sorry

/-- A mixed pair forces a quantitative loss even when n is odd. -/
theorem loopless_gap (M : Board n n) (hn : 5 ≤ n)
    (bad : ∃ i j, mixed (offDiag n) M (n-2) i j) :
    4*(n-2)*count (offDiag n) M + (n-2)*(n-3)^2 ≤
      4*n*halfProduct (n-1)*halfProduct (n-2) := by sorry

theorem loopless_equality (M : Board n n) (hn : 6 ≤ n) :
    count (offDiag n) M = halfProduct n * halfProduct (n-2) ↔
      Split (offDiag n) M (n-2) := by sorry

end CheckerboardsChallenge
