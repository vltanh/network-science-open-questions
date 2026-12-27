module

public import Mathlib.Data.Fintype.List
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signed diagrams for minors of the simple-path matrix

All weights lie in a commutative ring. A path has no repeated vertex.
A choice of acyclic marks yields a finite signed sum indexed by one
row permutation and one terminal list per target. Auxiliary slots
use marked chains or stays. For marks covering an acyclic
support only the linking sum remains. On a directed circuit every
nonempty minor is a power of the cycle factor times a linking sum
on a line cut at any selected target.

A matrix of arbitrary size occurs up to a factor of two on opposite
sides of a separator of size two. An unweighted family has simple-path
minors of unbounded order with nonzero determinant across this cut.
-/

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PathMinors

variable {V R : Type} [CommRing R]

/-- Terminal vertex of a walk, listing the vertices after its start. -/
def finish : V → List V → V
  | i, [] => i
  | _, k :: l => finish k l

/-- The product of successive arc weights. Missing arcs have weight zero. -/
def cost (A : Matrix V V R) : V → List V → R
  | _, [] => 1
  | i, k :: l => A i k * cost A k l

/-- A terminal list may contain its start exactly when its first step is marked. -/
def rule (D : V → V → Prop) (i : V) : List V → Prop
  | [] => True
  | k :: l => (i ∈ k :: l ↔ D i k)

/-- A return to the start gives a negative sign. -/
def signed (A : Matrix V V R) (i : V) (l : List V) : R :=
  if i ∈ l then -cost A i l else cost A i l

/-- Marked arcs contribute their negative weight to the auxiliary columns. -/
def edge (A : Matrix V V R) (D : V → V → Prop) (i j : V) : R :=
  if i = j then 1 else if D i j then -A i j else 0

variable [Fintype V]

/-- A loop or a nontrivial cycle of marked arcs is forbidden. -/
def Acyclic (D : V → V → Prop) : Prop :=
  (∀ i, ¬ D i i) ∧ ∀ σ : Perm V, (∀ j, σ j ≠ j → D (σ j) j) → σ = 1

/-- Lists ending at j with no repetitions after the initial vertex i.
A single return to i is permitted. -/
def words (i j : V) : Finset (List V) :=
  ((univ : Finset {l : List V // l.Nodup}).image Subtype.val).filter (fun l => finish i l = j)

/-- Vertices after the start in a simple directed path. -/
def simple (i j : V) : Finset (List V) := (words i j).filter (fun l => i ∉ l)

/-- The finite simple-path matrix, with the empty path on the diagonal. -/
def paths (A : Matrix V V R) : Matrix V V R :=
  Matrix.of fun i j => ∑ l ∈ simple i j, cost A i l

/-- The columns are ordered by pairing each source x with its target τ x. -/
def minor (P : Matrix V V R) (U : Finset V) (τ : Perm V) : R :=
  (P.submatrix (fun x : U => x.val) (fun x : U => τ x.val)).det

/-- Terminal lists at a target slot. -/
def tips (D : V → V → Prop) (i j : V) : Finset (List V) := (words i j).filter (rule D i)

/-- A target slot takes a terminal list. Other slots allow a stay or one marked arc. -/
def choices (D : V → V → Prop) (U : Finset V) (τ σ : Perm V) (x : V) : Finset (List V) :=
  if x ∈ U then tips D (σ x) (τ x) else if σ x = x ∨ D (σ x) x then {[]} else ∅

/-- Contribution at one slot in a diagram. -/
def localWeight (A : Matrix V V R) (U : Finset V) (σ : Perm V) (x : V) (l : List V) : R :=
  if x ∈ U then signed A (σ x) l else if σ x = x then 1 else -A (σ x) x

/-- Signed weight of all diagrams, using one row and one list per slot. -/
def diagrams (A : Matrix V V R) (D : V → V → Prop) (U : Finset V) (τ : Perm V) : R :=
  ∑ σ : Perm V, (Perm.sign σ : ℤ) *
    ∑ l ∈ Fintype.piFinset (choices D U τ σ), ∏ x, localWeight A U σ x (l x)

/-- Signed weight of the linkings encoded by the auxiliary arcs alone. -/
def linking (A : Matrix V V R) (D : V → V → Prop) (U : Finset V) (τ : Perm V) : R :=
  ∑ σ : Perm V, (Perm.sign σ : ℤ) * ∏ x,
    if x ∈ U then (if σ x = τ x then 1 else 0) else edge A D (σ x) x

/-- Repeated succession from each vertex lists all vertices exactly once before closing. -/
def Circuit (f : Perm V) : Prop :=
  ∀ i, Function.Bijective (fun k : Fin (Fintype.card V) => (⇑f)^[k.val] i) ∧
    (⇑f)^[Fintype.card V] i = i

/-- Weight w i lies on the arc from i to its successor. -/
def cycle (f : Perm V) (w : V → R) : Matrix V V R :=
  Matrix.of fun i j => if f i = j then w i else 0

/-- The line obtained by removing the arc out of z. -/
def cut (f : Perm V) (z : V) (i j : V) : Prop := i ≠ z ∧ f i = j

variable {I J : Type}

/-- Distinct copies of the row and column sets and a pair of gates. -/
abbrev Layer (I J : Type) := (I ⊕ J) ⊕ Bool

def src (i : I) : Layer I J := .inl (.inl i)

def dst (j : J) : Layer I J := .inl (.inr j)

def gate (b : Bool) : Layer I J := .inr b

/-- Unit arcs from the left to both gates and from both gates to the right.
The matrix C supplies the weights back from the right to the left. -/
def network (C : Matrix I J R) : Matrix (Layer I J) (Layer I J) R :=
  Matrix.of fun u v =>
    match u, v with
    | .inl (.inl _), .inr _ => 1
    | .inr _, .inl (.inr _) => 1
    | .inl (.inr j), .inl (.inl i) => C i j
    | _, _ => 0

/-- A family of disjoint simple paths with nonzero weight products. -/
def Routing {K : Type} (A : Matrix V V R) (s t : K → V) (l : K → List V) : Prop :=
  (∀ k, l k ∈ simple (s k) (t k) ∧ cost A (s k) (l k) ≠ 0) ∧
  ∀ a b, a ≠ b → ∀ x ∈ s a :: l a, x ∉ s b :: l b

variable [Fintype I] [Fintype J]

/-- Simple-path submatrix from the left to the right. -/
def transfer (C : Matrix I J R) : Matrix I J R := (paths (network C)).submatrix src dst

/-- Border H minus the all-ones matrix to give zero row and column sums. -/
def border (H : Matrix I J R) : Matrix (Option I) (Option J) R :=
  Matrix.of fun i j =>
    match i, j with
    | some x, some y => H x y - 1
    | some x, none => -∑ y, (H x y - 1)
    | none, some y => -∑ x, (H x y - 1)
    | none, none => ∑ x, ∑ y, (H x y - 1)

end PathMinors
-- END SHARED DEFINITIONS

open PathMinors
open scoped Classical

namespace PathMinorsChallenge

variable {V R : Type} [CommRing R] [Fintype V]

theorem split (i j : V) (F : List V → R) :
    (∑ l ∈ words i j, F l) =
      (if i = j then F [] else 0) + ∑ k, ∑ l ∈ simple k j, F (k :: l) := by sorry

theorem local_cancel (A : Matrix V V R) (D : V → V → Prop) (i j : V) :
    (∑ l ∈ tips D i j, signed A i l) =
      paths A i j - ∑ k, if D i k then A i k * paths A k j else 0 := by sorry

theorem mark_det (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D) :
    (Matrix.of (edge A D)).det = 1 := by sorry

theorem all_minors (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = diagrams A D U τ := by sorry

theorem increasing (D : V → V → Prop) (r : V → ℕ) (up : ∀ i j, D i j → r i < r j) :
    Acyclic D := by sorry

theorem acyclic_minors (A : Matrix V V R) (D : V → V → Prop) (r : V → ℕ)
    (up : ∀ i j, D i j → r i < r j) (supp : ∀ i j, A i j ≠ 0 → D i j)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = linking A D U τ := by sorry

theorem next_step (f : Perm V) (w : V → R) {i j : V} (ne : i ≠ j) :
    paths (cycle f w) i j = w i * paths (cycle f w) (f i) j := by sorry

theorem return_weight {f : Perm V} (h : Circuit f) (w : V → R) (i : V) :
    w i * paths (cycle f w) (f i) i = ∏ x, w x := by sorry

theorem cut_acyclic {f : Perm V} (h : Circuit f) (z : V) : Acyclic (cut f z) := by sorry

theorem cycle_minors {f : Perm V} (h : Circuit f) (w : V → R)
    (U : Finset V) (τ : Perm V) {a : V} (ha : a ∈ U) :
    minor (paths (cycle f w)) U τ =
      (1 - ∏ x, w x) ^ (#U - 1) * linking (cycle f w) (cut f (τ a)) U τ := by sorry

theorem full_cycle {f : Perm V} (h : Circuit f) (w : V → R) :
    (paths (cycle f w)).det = (1 - ∏ x, w x) ^ (Fintype.card V - 1) := by sorry

variable {I J : Type} [Fintype I] [Fintype J]

theorem bottleneck {K : Type} [Fintype K] (C : Matrix I J R) (s : K → I) (t : K → J)
    (l : K → List (Layer I J)) (p : Routing (network C) (src ∘ s) (dst ∘ t) l) :
    Fintype.card K ≤ 2 := by sorry

theorem two_gates (C : Matrix I J R) (i : I) (j : J) :
    transfer C i j = 2 * (1 + ∑ y ∈ univ.erase j, ∑ x ∈ univ.erase i, C x y) := by sorry

theorem universal (H : Matrix I J R) :
    (transfer (border H)).submatrix some some = (2 : R) • H := by sorry

theorem unweighted (I : Type) [Fintype I] :
    (transfer (1 : Matrix I I ℤ)).det =
      2 ^ Fintype.card I * (1 + Fintype.card I * ((Fintype.card I : ℤ) - 1)) := by sorry

end PathMinorsChallenge
