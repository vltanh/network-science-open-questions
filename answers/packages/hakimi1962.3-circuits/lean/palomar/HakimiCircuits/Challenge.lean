module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def total (A : Adj) (V : Finset ℕ) : ℕ := ∑ x ∈ V, row A V x

def mass (A : Adj) (V : Finset ℕ) := total A V / 2

def pathsAux (A : Adj) : ℕ → Finset ℕ → ℕ → ℕ → ℕ
  | 0, _, x, y => if x=y then 1 else 0
  | n+1, V, x, y =>
    if x=y then 1 else ∑ i ∈ V.erase x, A x i * pathsAux A n (V.erase x) i y

def paths (A : Adj) (V : Finset ℕ) (x y : ℕ) := pathsAux A V.card V x y

def weight (d : ℕ) := max 1 (d * d / 4)

def marked (V : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ V, a i * ∏ j ∈ V.erase i, b j

def inside (A : Adj) (V : Finset ℕ) (s t : ℕ) :=
  ∏ i ∈ (V.erase s).erase t, weight (row A V i)

def pathBound (A : Adj) (V : Finset ℕ) (s t : ℕ) :=
  row A V s * (row A V t * inside A V s t)

def peak : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n+5 => 3*peak (n+2)

inductive Chain (A : Adj) : Finset ℕ → ℕ → ℕ → Prop where
  | last {V : Finset ℕ} {t : ℕ} (ht : t ∈ V) (h : mass A V = 0) : Chain A V t t
  | more {V : Finset ℕ} {s t i : ℕ} (hs : s ∈ V) (hst : s ≠ t) (hi : i ∈ V.erase s)
      (he : A s i = row A V s) (hl : 2 ≤ A s i) (hu : A s i ≤ 4)
      (sub : Chain A (V.erase s) i t) : Chain A V s t

def digon (x : ℕ) := x.choose 2

def ordered (A : Adj) (V : Finset ℕ) (i j : ℕ) :=
  if i<j then paths A V i j else 0

def around (A : Adj) (V : Finset ℕ) (x : ℕ → ℕ) :=
  (∑ i ∈ V, digon (x i)) +
  ∑ i ∈ V, ∑ j ∈ V, ordered A V i j * x i * x j

def countAux (A : Adj) : ℕ → Finset ℕ → ℕ
  | 0, _ => 0
  | k+1, V =>
    if h : V.Nonempty then
      let x := V.max' h
      countAux A k (V.erase x) + around A (V.erase x) (A x)
    else 0

def circuits (A : Adj) (V : Finset ℕ) := countAux A V.card V

structure Labels (V : Finset ℕ) (σ : ℕ → ℕ) : Prop where
  mem : ∀ i ∈ V, σ i ∈ V
  inj : ∀ i ∈ V, ∀ j ∈ V, σ i = σ j → i = j
  onto : ∀ j ∈ V, ∃ i ∈ V, σ i = j

structure ListData (d : ℕ → ℕ) (V : Finset ℕ) (h D s : ℕ) : Prop where
  top : ∀ i ∈ V, i < h
  bounds : ∀ i ∈ V, 1 ≤ d i ∧ d i ≤ D
  budget : (∑ i ∈ V, d i) = D+2*s

structure Realizes (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (h D : ℕ) : Prop where
  graph : Undirected A
  labels : Labels V σ
  hub : row A (insert h V) h = D
  degrees : ∀ i ∈ V, row A (insert h V) i = d (σ i)

structure Fits (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (s : ℕ) : Prop where
  graph : Undirected A
  labels : Labels V σ
  edges : mass A V = s
  cap : ∀ i ∈ V, row A V i ≤ d (σ i)

def spare (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) (i : ℕ) :=
  d (σ i) - row A V i

def attach (A : Adj) (V : Finset ℕ) (h : ℕ) (w : ℕ → ℕ) : Adj :=
  fun i j => if i=h then (if j=h then 0 else w j)
    else if j=h then w i else if i ∈ V ∧ j ∈ V then A i j else 0

def score (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) :=
  circuits A V + around A V (spare A V d σ)

def actors (A : Adj) (V : Finset ℕ) :=
  V.filter (fun i => 0 < row A V i)

def quadratic (p : Adj) (W : Finset ℕ) (w : ℕ → ℕ) :=
  ∑ i ∈ W, ∑ j ∈ W, p i j * w i * w j

def linear (p : Adj) (W : Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ W, (p i j + p j i) * w j

def adjustment (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) :=
  ∑ i ∈ actors A V, row A V i * d (σ i)

def baseCost (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) :=
  circuits A V + ∑ i ∈ V, (digon (d i) + digon (row A V i + 1))

def benefit (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) :=
  quadratic (ordered A V) (actors A V) (spare A V d σ)

def factor (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) (i : ℕ) :=
  linear (ordered A V) ((actors A V).erase i) (spare A V d σ) i

structure Offers (P V : Finset ℕ) (d : ℕ → ℕ) (s : ℕ) : Prop where
  sub : P ⊆ V
  low : ∀ i ∈ V, i ∉ P →
    2*s ≤ (P.filter (fun j => min s (d i) ≤ d j ∧ d j ≤ d i)).card
  high : ∀ i ∈ V, i ∉ P →
    2*s ≤ (P.filter (fun j => d i ≤ d j)).card

def swapAt (i j a : ℕ) : ℕ :=
  if a=i then j else if a=j then i else a

def Limited (P : Finset ℕ) (A : Adj) (V : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ i ∈ actors A V, σ i ∈ P

def Improves (up : Bool) (old new : ℕ) : Prop :=
  if up then old ≤ new else new ≤ old

def Optimal (up : Bool) (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (h D : ℕ) :=
  Realizes A σ d V h D ∧
    ∀ B τ, Realizes B τ d V h D →
      Improves up (circuits B (insert h V)) (circuits A (insert h V))

end HakimiCircuits

open HakimiCircuits

namespace HakimiCircuitsChallenge

variable {V U P : Finset ℕ} {A B : Adj} {d σ τ : ℕ → ℕ}
variable {s t v i j x y k m h D : ℕ}

theorem score_iff (hd : ListData d V h D s) :
    (∃ A σ, Realizes A σ d V h D ∧ circuits A (insert h V) = k) ↔
    (∃ A σ, Fits A σ d V s ∧ score A σ d V = k) := by sorry

theorem hub_identity (hf : Fits A σ d V s) :
    score A σ d V + adjustment A V d σ = baseCost A V d + benefit A V d σ := by sorry

theorem score_affine (hf : Fits A σ d V s) (hf' : Fits A τ d V s)
    (hi : i ∈ actors A V)
    (hs : ∀ j ∈ (actors A V).erase i, τ j = σ j) :
    score A τ d V + row A V i*d (τ i) + factor A V d σ i*d (σ i) =
    score A σ d V + row A V i*d (σ i) + factor A V d σ i*d (τ i) := by sorry

theorem improve_one (up : Bool) (hf : Fits A σ d V s) (hp : Offers P V d s)
    (hi : i ∈ actors A V) (out : σ i ∉ P) :
    ∃ j ∈ V, j ∉ actors A V ∧ σ j ∈ P ∧ Fits A (σ ∘ swapAt i j) d V s ∧
      Improves up (score A σ d V) (score A (σ ∘ swapAt i j) d V) := by sorry

theorem offers_small (d : ℕ → ℕ) (V : Finset ℕ) (s : ℕ) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) := by sorry

theorem threshold_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    (∃ A σ, Realizes A σ d V h D ∧ Improves up k (circuits A (insert h V))) ↔
    (∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧ Improves up k (score A σ d V)) := by sorry

theorem optimal_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    Optimal up A σ d V h D ↔
    Realizes A σ d V h D ∧
      ∀ B τ, Fits B τ d V s → Limited P B V τ →
        Improves up (score B τ d V) (score A σ d V) := by sorry

theorem pool_tie (up : Bool) (hd : ListData d V h D s)
    (hp : Offers P V d s) (ho : Optimal up A σ d V h D) :
    ∃ τ, Fits A τ d V s ∧ Limited P A V τ ∧
      score A τ d V = circuits A (insert h V) := by sorry

theorem restricted_extrema (hd : ListData d V h D s) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) ∧
      ∀ up : Bool, ∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧
        Optimal up (attach A V h (spare A V d σ)) σ d V h D := by sorry

theorem marked_bound (V : Finset ℕ) (a b c : ℕ → ℕ)
    (ha : ∀ i ∈ V, a i ≤ c i)
    (hb : ∀ i ∈ V, 2*b i+a i ≤ 2*c i) :
    marked V a b ≤ V.prod c ∧
    2 * V.prod b + marked V a b ≤ 2 * V.prod c := by sorry

theorem rounded_paths (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) :
    paths A V s t ^ 2 ≤ pathBound A V s t := by sorry

theorem peak_list (L : List ℕ) : L.prod ≤ peak L.sum ∧
    (9*L.prod > 8*peak L.sum → L.prod = peak L.sum) := by sorry

theorem peak_partition (m : ℕ) :
    ∃ L : List ℕ, L.sum = m ∧ L.prod = peak m ∧ ∀ x ∈ L, 1 ≤ x := by sorry

theorem paths_peak (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V) :
    paths A V s t ≤ peak (mass A V) := by sorry

theorem paths_two (hg : Undirected A) (hs : s ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x ≠ y) (hm : mass A V ≠ 1) :
    2*(paths A V s x + paths A V s y) ≤ 3*peak (mass A V) := by sorry

theorem path_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 2 ≤ mass A V) :
    8 * paths A V s t ≤ 7 * peak (mass A V) ∨
      (Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
        9 * paths A V s t = 8 * peak (mass A V))) := by sorry

theorem circuit_peak (hg : Undirected A) (V : Finset ℕ) :
    circuits A V + 2 ≤ 2 * peak (mass A V) := by sorry

theorem degree_cap (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V)) :
    row A V v ≤ 11 := by sorry

theorem large_pair (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V))
    (size : 5 ≤ mass A V) (lower : 3 ≤ row A V v) :
    ∃ i ∈ V, ∃ j ∈ V, i<j ∧ 0<A v i ∧ 0<A v j ∧
       2 * peak (mass A V) < (if row A V v ≤ 5 then 9 else 5) * paths A V i j := by sorry

theorem run_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 10 ≤ mass A V)
    (high : 8 * peak (mass A V + 15) ≤ 9 * (15 + circuits A V + 243 * paths A V s t)) :
    Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
      9 * paths A V s t = 8 * peak (mass A V)) := by sorry

end HakimiCircuitsChallenge
