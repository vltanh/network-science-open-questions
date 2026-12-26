module

public import Checkerboards.Loopless

public section

open Finset Checkerboards

namespace CheckerboardsChallenge

variable {m n q : ℕ} {G M : Board m n}

/-- The balanced product equals the sharp integer quadratic bound. -/
theorem floor_formula (t : ℕ) : halfProduct t = t^2 / 4 := by
  exact Checkerboards.floor_formula t

/-- A quantitative upper bound with arbitrary forbidden cells and actual column margins. -/
theorem masked (h : ∀ i j, i ≠ j → (common G i j).card ≤ q) :
    4*q*count G M + (q-1)*defect G M q ≤ 4*halfProduct q*margin G M := by
  exact Checkerboards.masked h

/-- The rectangular maximum from Moon and Moser's bipartite tournament theorem. -/
theorem rectangle (M : Board m n) :
    count (allCells m n) M ≤ halfProduct m * halfProduct n := by
  exact Checkerboards.rectangle M

theorem rectangle_attained (m n : ℕ) :
    count (allCells m n) (blocks m n) = halfProduct m * halfProduct n := by
  exact Checkerboards.rectangle_attained m n

theorem rectangle_equality (M : Board m n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    count (allCells m n) M = halfProduct m * halfProduct n ↔
      Split (allCells m n) M n := by
  exact Checkerboards.rectangle_equality M hm hn

/-- Entry edits to a matrix with two complementary row types. -/
theorem stability (M : Board m n) (hm : 0 < m) (hn : 2 ≤ n) :
    ∃ r c, m*(n-1)*edits M r c ≤
      16*(halfProduct m * halfProduct n - count (allCells m n) M) := by
  exact Checkerboards.stability M hm hn

/-- Exact maximum for rectangles avoiding a forbidden diagonal. -/
theorem loopless (M : Board n n) (hn : 4 ≤ n) :
    count (offDiag n) M ≤ halfProduct n * halfProduct (n-2) := by
  exact Checkerboards.loopless M hn

theorem loopless_attained (n : ℕ) (hn : 4 ≤ n) :
    count (offDiag n) (blocks n n) = halfProduct n * halfProduct (n-2) := by
  exact Checkerboards.loopless_attained n hn

/-- A mixed pair forces a quantitative loss even when n is odd. -/
theorem loopless_gap (M : Board n n) (hn : 5 ≤ n)
    (bad : ∃ i j, mixed (offDiag n) M (n-2) i j) :
    4*(n-2)*count (offDiag n) M + (n-2)*(n-3)^2 ≤
      4*n*halfProduct (n-1)*halfProduct (n-2) := by
  exact Checkerboards.loopless_gap M hn bad

theorem loopless_equality (M : Board n n) (hn : 6 ≤ n) :
    count (offDiag n) M = halfProduct n * halfProduct (n-2) ↔
      Split (offDiag n) M (n-2) := by
  exact Checkerboards.loopless_equality M hn

end CheckerboardsChallenge
