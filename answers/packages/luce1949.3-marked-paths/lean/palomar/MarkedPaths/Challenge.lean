module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace MarkedPaths

variable {V A : Type*}

/-- The word lists successive vertices after the starting vertex. -/
def finish (i : V) : List V → V
  | [] => i
  | u :: w => finish u w

variable [Ring A] (X : Matrix V V A)

/-- Edge weights multiply in the order of traversal. -/
def weight (i : V) : List V → A
  | [] => 1
  | u :: w => X i u * weight u w

variable [DecidableEq V]

/-- A simple path with prescribed endpoint and required vertices. -/
def term (S : Finset V) (i j : V) (w : List V) : A :=
  if finish i w = j ∧ (i :: w).Nodup ∧ S ⊆ (i :: w).toFinset then weight X i w else 0

variable [Fintype V]

/-- Matrix of weighted simple paths whose vertices include S. -/
def paths (t : ℕ) (S : Finset V) : Matrix V V A :=
  Matrix.of fun i j => ∑ f : Fin t → V, term X S i j (List.ofFn f)

/-- A walk contributes once if some vertex repeats, including the endpoints. -/
def redundant (t : ℕ) : Matrix V V A :=
  Matrix.of fun i j => ∑ f : Fin t → V,
    let w := List.ofFn f
    if finish i w = j ∧ ¬(i :: w).Nodup then weight X i w else 0

/-- The interior consists of a simple path of length t containing both distinct endpoints.
The full walk has length t + 2. -/
def double (t : ℕ) : Matrix V V A :=
  Matrix.of fun i j =>
    if i = j then 0 else ∑ u, ∑ f : Fin t → V,
      let w := List.ofFn f
      if (u :: w).Nodup ∧ i ∈ u :: w ∧ j ∈ u :: w
      then X i u * weight X u w * X (finish u w) j else 0

/-- Isolate a vertex by zeroing its row and column. -/
def isolate (i : V) : Matrix V V A :=
  Matrix.of fun u v => if u = i ∨ v = i then 0 else X u v

/-- Both endpoints already occur, so a table needs only interior marks. -/
def lookup (T : Finset V → Matrix V V A) (S : Finset V) (i j : V) : A :=
  T ((S.erase i).erase j) i j

variable (H : ℕ → Matrix V V A)

/-- One step of the table with target length N. The empty mark reads H. -/
def advance (N t : ℕ) (T : Finset V → Matrix V V A) (S : Finset V) : Matrix V V A :=
  if S = ∅ then X ^ (t + 1) - H (t + 1)
  else if S.card ≤ t ∧ S.card + (t + 1) ≤ N then
    Matrix.of fun i j =>
      if i = j ∨ i ∈ S ∨ j ∈ S then 0
      else ∑ u, X i u * (lookup T S u j - lookup T (insert i S) u j)
  else 0

/-- Every table layer uses the preceding layer on the same matrix. -/
def table (N : ℕ) : ℕ → Finset V → Matrix V V A
  | 0 => fun S => if S = ∅ then 1 else 0
  | t + 1 => advance X H N t (table N t)

/-- Read the requested redundancy matrix from a layer for tails of length n. -/
def assemble (n : ℕ) (T : Finset V → Matrix V V A) : Matrix V V A :=
  X * H n + Matrix.of fun i j => ∑ u, X i u * lookup T {i} u j

/-- Matrix for length n + 1 computed on X from H through length n. -/
def predict (n : ℕ) : Matrix V V A :=
  assemble X H n (table X H (n + 1) n)

/-- The double repetition term at length t + 2 computed from H through length t. -/
def correction (t : ℕ) : Matrix V V A :=
  Matrix.of fun i j =>
    if i = j then 0
    else (X * Matrix.of (lookup (table X H (t + 2) t) {i, j}) * X) i j

/-- Zero the r-mark cells at length t, then apply the usual recurrence for d steps. -/
def cut (N t r : ℕ) : ℕ → Finset V → Matrix V V A
  | 0 => fun S => if S.card = r then 0 else table X H N t S
  | d + 1 => advance X H N (t + d) (cut N t r d)

/-- Prediction at target length t + r after suppressing the r-mark cells at length t. -/
def pruned (t r : ℕ) : Matrix V V A :=
  assemble X H (t + r - 1) (cut X H (t + r) t r (r - 1))

/-- Unit weights on all arcs between distinct vertices. -/
def complete (V : Type*) [DecidableEq V] : Matrix V V ℤ :=
  Matrix.of fun i j => if i = j then 0 else 1

end MarkedPaths

open MarkedPaths

namespace MarkedPathsChallenge

variable {V A : Type*} [Ring A] [DecidableEq V] [Fintype V] (X : Matrix V V A)
  (H : ℕ → Matrix V V A)

theorem complement (t : ℕ) : paths X t ∅ = X ^ t - redundant X t := by sorry

theorem diagonal (t : ℕ) (i : V) :
    redundant X (t + 1) i i = (X ^ (t + 1)) i i := by sorry

theorem saturation (t : ℕ) (ht : Fintype.card V ≤ t) : redundant X t = X ^ t := by sorry

theorem left_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      (X * (paths X t (S.erase i) - paths X t (insert i S))) i j := by sorry

theorem right_step (t : ℕ) (S : Finset V) (i j : V) :
    paths X (t + 1) S i j =
      ((paths X t (S.erase j) - paths X t (insert j S)) * X) i j := by sorry

theorem one_sided (t : ℕ) (i j : V) :
    redundant X (t + 1) i j =
      (X * redundant X t) i j + (X * paths X t {i}) i j := by sorry

theorem drop_ends (t : ℕ) (S : Finset V) (i j : V) :
    paths X t ((S.erase i).erase j) i j = paths X t S i j := by sorry

theorem overfull (t : ℕ) (S : Finset V) (i j : V)
    (hi : i ∉ S) (hj : j ∉ S) (h : t < S.card) :
    paths X (t + 1) S i j = 0 := by sorry

theorem lookup_correct (N t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k)
    (S : Finset V) (i j : V) (hs : S.card + t ≤ N) :
    lookup (table X H N t) S i j = paths X t S i j := by sorry

theorem mask_bound (N t : ℕ) (S : Finset V) (h : (N - 1) / 2 < S.card) :
    table X H N t S = 0 := by sorry

theorem prediction (n : ℕ) (hist : ∀ k ≤ n, H k = redundant X k) :
    redundant X (n + 1) = predict X H n := by sorry

theorem double_eq (t : ℕ) (i j : V) :
    double X t i j = if i = j then 0 else (X * paths X t {i, j} * X) i j := by sorry

theorem correction_eq (t : ℕ) (hist : ∀ k ≤ t, H k = redundant X k) :
    correction X H t = double X t := by sorry

theorem full_formula (t : ℕ) (hist : ∀ k ≤ t + 1, H k = redundant X k) (i j : V) :
    redundant X (t + 2) i j = if i = j then (X ^ (t + 2)) i i
    else (X * H (t + 1) + H (t + 1) * X - X * H t * X - correction X H t) i j := by sorry

theorem isolate_eq (t : ℕ) (a : V) :
    paths (isolate X a) (t + 1) ∅ = paths X (t + 1) ∅ - paths X (t + 1) {a} := by sorry

theorem deletion_formula (t : ℕ) (i j : V) :
    redundant X (t + 2) i j =
      (X ^ (t + 2) - X * ((isolate X i) ^ (t + 1) -
        redundant (isolate X i) (t + 1))) i j := by sorry

theorem complete_entry (t : ℕ) (S : Finset V) (i j : V) (hc : S.card < t)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hq : t + 1 ≤ Fintype.card V) :
    paths (complete V) t S i j =
      (((t - 1).factorial * (Fintype.card V - 2 - S.card).choose (t - 1 - S.card) : ℕ) : ℤ) := by sorry

theorem sharp_loss (H : ℕ → Matrix V V ℤ) (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j - pruned (complete V) H t r i j =
      (-1) ^ (r - 1) * ((Fintype.card V - 2).descFactorial r : ℕ) *
      (((t - 1).factorial * (Fintype.card V - 2 - r).choose (t - 1 - r) : ℕ) : ℤ) := by sorry

theorem sharp_ne (H : ℕ → Matrix V V ℤ) (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j ≠ pruned (complete V) H t r i j := by sorry

end MarkedPathsChallenge
