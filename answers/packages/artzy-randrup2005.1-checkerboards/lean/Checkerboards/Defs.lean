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
