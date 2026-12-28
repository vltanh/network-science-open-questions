module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Parity of reduced strongly connected multidigraphs

Splitting the first eligible vertex and inserting the split at
an arbitrary label matches the high and low classes in successive
orders. The normalized count factors by one plus the vertex
variable. Every interior coefficient of the quotient is positive.
-/

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace KernelParity

/-- A directed multiplicity matrix on the ordered labels. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → ℕ

variable {n : ℕ}

def indeg (G : Graph n) (j : Fin n) := ∑ i, G i j

def outdeg (G : Graph n) (i : Fin n) := ∑ j, G i j

def arcs (G : Graph n) := ∑ i, outdeg G i

/-- No nonempty proper set is closed under outgoing arcs. -/
def Strong (G : Graph n) : Prop :=
  ∀ P : Fin n → Prop, (∀ i j, 0 < G i j → P i → P j) → ∀ i j, P i → P j

/-- Both degrees are positive, with no vertex of type (1,1). -/
def Reduced (G : Graph n) : Prop :=
  ∀ i, 0 < indeg G i ∧ 0 < outdeg G i ∧ 3 ≤ indeg G i + outdeg G i

def Kernel (r : ℕ) (G : Graph n) := Reduced G ∧ Strong G ∧ arcs G = n+r

def Mixed (G : Graph n) (x : Fin n) := 1 < indeg G x ∧ 1 < outdeg G x

/-- A merge whose unique outgoing arc enters a split. -/
def Forced (G : Graph n) (x y : Fin n) :=
  1 < indeg G x ∧ outdeg G x = 1 ∧ 0 < G x y ∧ indeg G y = 1 ∧ 1 < outdeg G y

def Anchor (G : Graph n) (x : Fin n) :=
  Mixed G x ∨ ∃ y, Forced G x y

def First (G : Graph n) (x : Fin n) :=
  Anchor G x ∧ ∀ y, Anchor G y → x ≤ y

def High (G : Graph n) := ∃ x, First G x ∧ Mixed G x

def Low (G : Graph n) := ∃ x y, First G x ∧ Forced G x y

/-- Insert a split at y and let the former mixed vertex become a merge. -/
def expand (G : Graph n) (x : Fin n) (y : Fin (n+1)) : Graph (n+1) :=
  y.insertNth (α := fun _ => Fin (n+1) → ℕ)
    (y.insertNth (α := fun _ => ℕ) 0 (G x))
    (fun i => y.insertNth (α := fun _ => ℕ) (if i = x then 1 else 0)
      (fun j => if i = x then 0 else G i j))

/-- Delete y and give its outgoing arcs to the vertex indexed by x after deletion. -/
def contract (H : Graph (n+1)) (x : Fin n) (y : Fin (n+1)) : Graph n :=
  fun i j => H (if i = x then y else y.succAbove i) (y.succAbove j)

/-- Compensation for indistinguishable parallel arcs at each ordered pair. -/
def weight (G : Graph n) : ℚ :=
  (∏ i, ∏ j, ((G i j).factorial : ℚ))⁻¹

/-- All kernels with n labels and r more arcs than vertices. -/
def kernels (r n : ℕ) : Finset (Graph n) :=
  (Fintype.piFinset (fun _ : Fin n =>
    Fintype.piFinset (fun _ : Fin n => range (n+r+1)))).filter (Kernel r)

def highSet (r n : ℕ) := (kernels r n).filter High

def lowSet (r n : ℕ) := (kernels r n).filter Low

/-- The coefficient of order n in the reduced kernel polynomial. -/
def mass (r n : ℕ) := (∑ G ∈ kernels r n, weight G) / (n.factorial : ℚ)

def highMass (r n : ℕ) := (∑ G ∈ highSet r n, weight G) / (n.factorial : ℚ)

/-- Coefficient indexed by deficiency d in the proposed expression. -/
def s (r d : ℕ) := highMass r (2*r-1-d)

/-- Reinsert chains of vertices of type (1,1) on the kernel arcs. -/
def series (r : ℕ) (z : ℚ) :=
  ∑ n ∈ range (2*r+1), mass r n * z^n / (1-z)^(r+n)

end KernelParity
-- END SHARED DEFINITIONS

open KernelParity
open scoped Classical

namespace KernelParityChallenge

theorem strong_iff {n : ℕ} (G : Graph n) :
    Strong G ↔ ∀ i j, Relation.ReflTransGen (fun u v => 0 < G u v) i j := by sorry

theorem bound {n r : ℕ} {G : Graph n} (h : Kernel r G) :
    n ≤ 2*r ∧ (High G → n < 2*r) := by sorry

theorem dichotomy {n r : ℕ} {G : Graph n} (hr : 0 < r) (h : Kernel r G) :
    (High G ∨ Low G) ∧ ¬(High G ∧ Low G) := by sorry

theorem split_kernel {n r : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    Kernel r (expand G x y) ↔ Kernel r G ∧ Mixed G x := by sorry

theorem split_first {n : ℕ} {G : Graph n} {x : Fin n} (y : Fin (n+1))
    (h : Mixed G x) :
    Forced (expand G x y) (y.succAbove x) y ∧
    (First (expand G x y) (y.succAbove x) ↔ First G x) := by sorry

theorem split_weight {n : ℕ} (G : Graph n) (x : Fin n) (y : Fin (n+1)) :
    weight (expand G x y) = weight G := by sorry

theorem inverse {n : ℕ} (G : Graph n) (H : Graph (n+1)) (x : Fin n) (y : Fin (n+1)) :
    contract (expand G x y) x y = G ∧
    (Forced H (y.succAbove x) y → expand (contract H x y) x y = H) := by sorry

theorem transfer (r n : ℕ) :
    (∑ H ∈ lowSet r (n+1), weight H) =
      (n+1 : ℚ) * ∑ G ∈ highSet r n, weight G := by sorry

theorem recurrence {r : ℕ} (hr : 0 < r) (n : ℕ) :
    mass r (n+1) = highMass r (n+1) + highMass r n := by sorry

theorem factor {r : ℕ} (hr : 0 < r) (u : ℚ) :
    (∑ n ∈ range (2*r+1), mass r n * u^n) =
      (1+u) * ∑ n ∈ range (2*r), highMass r n * u^n := by sorry

theorem parity {r : ℕ} (hr : 0 < r) :
    (∑ n ∈ range (2*r+1), (-1 : ℚ)^n * mass r n) = 0 := by sorry

theorem high_exists {n r : ℕ} (hn : 0 < n) (hnr : n < 2*r) :
    ∃ G : Graph n, Kernel r G ∧ High G := by sorry

theorem positive {r d : ℕ} (hd : d < 2*r-1) : 0 < s r d := by sorry

theorem shape {r : ℕ} (hr : 0 < r) {z : ℚ} (hz : z ≠ 1) :
    series r z = ∑ d ∈ range (2*r-1),
      s r d * z^(2*r-1-d) / (1-z)^(3*r-d) := by sorry

end KernelParityChallenge
