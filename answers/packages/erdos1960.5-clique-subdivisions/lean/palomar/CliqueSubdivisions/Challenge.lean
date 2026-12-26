module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite graphs, the full minimum-degree-two core and a supply of
disjoint arms for routing subdivisions. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k L : ℕ}

/-- Neighbours in a specified vertex set. -/
def nbr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (G.Adj v)

/-- The induced subgraph on S has minimum degree at least two. -/
def Thick (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, 2 ≤ (nbr G S x).card

/-- Union of all induced subgraphs of minimum degree at least two. -/
def core (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∃ S : Finset (Fin n), x ∈ S ∧ Thick G S

/-- The number of core vertices of core degree at least d. -/
def supply (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ :=
  ((core G).filter fun i => d ≤ (nbr G (core G) i).card).card

/-- Target degree and its upper tail, using all vertices of the target. -/
def deg (H : SimpleGraph (Fin k)) (i : Fin k) : ℕ :=
  (nbr H univ i).card

def demand (H : SimpleGraph (Fin k)) (d : ℕ) : ℕ :=
  (univ.filter fun i => d ≤ deg H i).card

/-- A simple path parameterized by integer time up to its length. -/
structure Route (G : SimpleGraph (Fin n)) (x y : Fin n) (L : ℕ) where
  len : ℕ
  pos : 0 < len
  bound : len ≤ L
  atStep : ℕ → Fin n
  start : atStep 0 = x
  finish : atStep len = y
  adj : ∀ t, t < len → G.Adj (atStep t) (atStep (t+1))
  inj : ∀ t u, t ≤ len → u ≤ len → atStep t = atStep u → t = u

def Interior {G : SimpleGraph (Fin n)} {x y : Fin n} (p : Route G x y L) (v : Fin n) : Prop :=
  ∃ t, 0 < t ∧ t < p.len ∧ p.atStep t = v

/-- A system of paths for the ordered edges. One can use either orientation
of an undirected edge. Paths belonging to different edges have disjoint interiors. -/
structure Model (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ) where
  root : Fin k ↪ Fin n
  path : ∀ i j, H.Adj i j → Route G (root i) (root j) L
  clear : ∀ i j (h : H.Adj i j) v, Interior (path i j h) v → ∀ u, v ≠ root u
  separate : ∀ i j u w (h : H.Adj i j) (h' : H.Adj u w) v,
    Interior (path i j h) v → Interior (path u w h') v →
      (i = u ∧ j = w) ∨ (i = w ∧ j = u)

/-- Existence of a subdivision with each path of length at most L. -/
def Contains (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ) : Prop :=
  Nonempty (Model H G L)

/-- Label (i,a) describes arm a of root i. Interior vertices of any
connecting path must have one of the two labels at its ends. -/
structure Router (G : SimpleGraph (Fin n)) (k L : ℕ) where
  root : Fin k ↪ Fin n
  cap : Fin k → ℕ
  enough : ∀ i d, i.val < supply G d → d ≤ cap i
  label : Fin n → Option (Fin k × ℕ)
  free : ∀ i, label (root i) = none
  link : ∀ i j, i ≠ j → ∀ a b, a < cap i → b < cap j →
    ∃ p : Route G (root i) (root j) L, ∀ x, Interior p x →
      label x = some (i, a) ∨ label x = some (j, b)

/-- First index with the indicated property. -/
def First (P : ℕ → Prop) (m : ℕ) : Prop := P m ∧ ∀ i < m, ¬ P i

/-- Relative degree weights at surplus j above two. -/
def coeff (j : ℕ) : ℝ := 2 / ((j + 2).factorial : ℝ)

/-- Finite coefficient of the truncated degree generating function.
The upper bound on one surplus is R+1. -/
def weight (s R t : ℕ) : ℝ :=
  ∑ x : Fin s → Fin (R+2), if (∑ i, (x i).val) = t then ∏ i, coeff (x i).val else 0

/-- Coefficient restricted by a lower bound on specified coordinates. -/
def restrictedWeight (s R t d : ℕ) (S : Finset (Fin s)) : ℝ :=
  ∑ x : Fin s → Fin (R+2), if (∑ i, (x i).val) = t ∧ (∀ i ∈ S, d ≤ (x i).val)
    then ∏ i, coeff (x i).val else 0

/-- Probability mass in a finite experiment. -/
def prob {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

/-- Binomial moments on a high-probability event in the experiment. -/
def moment {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (j : ℕ) : ℝ :=
  ∑ x, if B x then w x * ((X x).choose j : ℝ) else 0

/-- Finite linear combination of binomial moments truncated before r. -/
def inversion (j r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range r, (-1 : ℝ)^i * (j+i).choose j * f (j+i)

/-- Probability of at least k arrivals with the given Poisson mean. -/
def tail (rate : ℝ) (k : ℕ) : ℝ :=
  1 - ∑ j ∈ range k, Real.exp (-rate) * rate ^ j / j.factorial

/-- Twice the number of edges in the indicated vertex set, by ordered pairs. -/
def twice (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card

/-- Fixed-edge graphs having core vertex set S with the indicated internal edges. -/
def coreGraphs (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ) :
    Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => twice G univ = 2*m ∧ core G = S ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y

/-- A permutation orders all possible edges, indexed by Fin n.
The prefix through position m contains m.val + 1 edges. -/
def through (π : Equiv.Perm (Fin n)) (m : Fin n) : Finset (Fin n) :=
  (Iic m).image π

/-- Edges that cause loss of the property when deleted. -/
def pivots (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun e => P S ∧ ¬ P (S.erase e))

/-- The first success at zero-based position m, assuming failure initially. -/
def atStep (P : Finset (Fin n) → Prop) (π : Equiv.Perm (Fin n)) (m : Fin n) : Prop :=
  P (through π m) ∧ ¬ P ((Iio m).image π) ∧ ∀ i < m, ¬ P (through π i)

end

end CliqueSubdivisions

namespace CliqueSubdivisionsChallenge

open CliqueSubdivisions Finset Filter Topology
open scoped BigOperators Classical

variable {n k : ℕ}

theorem core_replacement (G F : SimpleGraph (Fin n)) (hf : Thick F (core G))
    (he : ∀ x ∉ core G, ∀ y, F.Adj x y → G.Adj x y) : core F = core G := by sorry

theorem uniform_core (H F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ)
    (hh : Thick H S) (hf : Thick F S) (he : twice H S = twice F S) :
    (coreGraphs H S m).card = (coreGraphs F S m).card := by sorry

theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by sorry

theorem degree_test (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (R : Router G k L) :
    Contains H G L ↔ ∀ d, demand H d ≤ supply G d := by sorry

theorem clique_test (G : SimpleGraph (Fin n)) (k L : ℕ) (hk : 3 ≤ k) (R : Router G k L) :
    Contains (⊤ : SimpleGraph (Fin k)) G L ↔ k ≤ supply G (k-1) := by sorry

theorem first_target (G : ℕ → SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) (L m D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H))
    (R : Router (G m) k L) (hd : ∀ i, deg H i ≤ D)
    (hl : ∀ d < D, demand H d ≤ supply (G m) d)
    (hf : First (fun i => demand H D ≤ supply (G i) D) m) :
    First (fun i => ∃ l, Contains H (G i) l) m := by sorry

theorem first_clique (G : ℕ → SimpleGraph (Fin n)) (k L m : ℕ) (hk : 3 ≤ k)
    (R : Router (G m) k L) (hf : First (fun i => k ≤ supply (G i) (k-1)) m) :
    First (fun i => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G i) l) m := by sorry

theorem weight_ratio (s R v : ℕ) :
    ((s : ℝ) - v) * weight s R v ≤ 3 * ((v : ℝ)+1) * weight s R (v+1) := by sorry

theorem weight_iteration (s R u j : ℕ) (hu : u < s) (hj : j ≤ u) :
    weight s R (u-j) ≤ (3 * (u : ℝ) / (s-u : ℝ)) ^ j * weight s R u := by sorry

theorem restriction_bound (s R u d : ℕ) (hu : u < s) (S : Finset (Fin s)) :
    restrictedWeight s R u d S ≤
      (∑ j : Fin (R+2), if d ≤ j.val then
        coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^S.card *
        weight s R u := by sorry

theorem weighted_moment (s R u d a : ℕ) (hu : u < s) :
    moment (fun x : Fin s → Fin (R+2) => ∏ i, coeff (x i).val)
      (fun x => (∑ i, (x i).val) = u)
      (fun x => (univ.filter fun i => d ≤ (x i).val).card) a ≤
    (s.choose a : ℝ) * ((∑ j : Fin (R+2), if d ≤ j.val then
      coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^a *
      weight s R u) := by sorry

theorem moment_error {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (B : Ω → Prop) (X : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (j r : ℕ) :
    |inversion j r (moment w B X) - prob w (fun x => B x ∧ X x = j)| ≤
      ((j+r).choose j : ℝ) * moment w B X (j+r) := by sorry

theorem restricted_tail {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (X : ∀ n, Ω n → ℕ) (rate : ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n) (X n) i)
      atTop (𝓝 (rate^i / i.factorial))) (k : ℕ) :
    Tendsto (fun n => prob (w n) (fun x => B n x ∧ k ≤ X n x))
      atTop (𝓝 (tail rate k)) := by sorry

theorem clique_limit {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (G : ∀ n, Ω n → SimpleGraph (Fin n)) (L : ℕ → ℕ) (k : ℕ) (rate : ℝ)
    (hk : 3 ≤ k) (hw : ∀ n x, 0 ≤ w n x) (h1 : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n)
      (fun x => supply (G n x) (k-1)) i) atTop (𝓝 (rate^i / i.factorial)))
    (hr : Tendsto (fun n => prob (w n)
      (fun x => Nonempty (Router (G n x) k (L n)))) atTop (𝓝 1)) :
    Tendsto (fun n => prob (w n)
      (fun x => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G n x) l))
      atTop (𝓝 (tail rate k)) := by sorry

theorem reverse_sum (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (w : Finset (Fin n) → ℝ) :
    ((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n), if atStep P π m then w (through π m)
      else 0) = ∑ π : Equiv.Perm (Fin n),
        (pivots P (through π m)).card * w (through π m) := by sorry

theorem reverse_bound (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (good bad : Finset (Fin n) → Prop) :
    (((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n),
       if atStep P π m ∧ good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0))^2 ≤
    (∑ π : Equiv.Perm (Fin n), if good (through π m) then
       ((pivots P (through π m)).card : ℝ)^2 else 0) *
    (∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0) := by sorry

end CliqueSubdivisionsChallenge
